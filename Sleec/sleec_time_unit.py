"""Time-unit abstraction for SLEEC bounded realizability.

Given a spec (or one decomposition component), let g be the gcd of every
deadline bound and every `for` duration, in seconds. Two rewrites divide all
constants by g:

  tight : every window [s, e] becomes [s/g, e/g] (what tools/normalize_time.py
          emits). A system schedule for the tight spec stretches (x -> g*x) to
          one for the original:   tight SAT on tau  =>  original SAT on stretch(tau).
  loose : as tight, but every NEGATIVE window becomes [s/g+1, e/g-1] (the
          obligation is dropped when that is empty) and relations that carry a
          strict comparison (happenBefore, mutualExclusive, until) are dropped.
          A system schedule for the original compresses (x -> floor(x/g)) to one
          for the loose spec:     loose UNSAT on tau =>  original UNSAT on stretch(tau).

stretch(tau) is the original-resolution environment with events at multiples
of g and measures held constant inside each unit. The two directions are
proved in README_realizability.md ("Time unit"). Per trace at unit g:

    loose UNSAT              -> UNREALIZABLE (a certificate for the original)
    loose SAT and tight SAT  -> REALIZABLE against g-aligned environments
    loose SAT and tight UNSAT-> undecided at g; retry at the next divisor of g

At g = 1 both rewrites are the original spec, so the descent always ends.

The completeness threshold scales with the constants:
    B_max(g) = (T_max/g + 2)^|R| * 2^(c_hb + c_un) * prod_j (N_j/g + 1)   [units]

Why gcd scaling alone is not verdict-preserving: `not X within 60` means
`x <= t-1 or x >= t+61`, and 1, 61 are not multiples of 60. See
experiments/chain.sleec (REALIZABLE at 60 s, UNREALIZABLE after /60).

Public API
----------
    compute_time_unit(spec_text, rule_names=None) -> UnitInfo
    rewrite(spec_text, g, mode)                    -> str
    stretch_trace(trace, g)                        -> dict
    b_max_at_unit(spec_text, g)                    -> dict (compute_b_max result on tight)
    bounded_unit_check(spec_text, N, ...)          -> UnitRunResult
    escalation_search(spec_text, args, ...)        -> dict (same shape as _search_one)
"""

from __future__ import annotations

import io
import contextlib
import os
import sys
from dataclasses import dataclass, field
from functools import reduce
from math import gcd
from typing import Dict, List, Optional, Set, Tuple

_HERE = os.path.dirname(os.path.abspath(__file__))
_TOOLS = os.path.join(_HERE, "tools")
_ANALYZER = os.path.join(os.path.dirname(_HERE), "Analyzer")
for _p in (_HERE, _ANALYZER, _TOOLS):
    if _p not in sys.path:
        sys.path.insert(0, _p)


# ---------------------------------------------------------------------------
# Time constants: reuse the TimeValue reader of tools/normalize_time.py
# (handles literals and named constants, all SLEEC units).
# ---------------------------------------------------------------------------

from normalize_time import _time_value_to_seconds  # noqa: E402


# ---------------------------------------------------------------------------
# AST scan
# ---------------------------------------------------------------------------

@dataclass
class _Occ:
    node: object
    neg: bool
    start: int                      # seconds
    end: int                        # seconds; -1 == eventually
    limit_span: Optional[Tuple[int, int]]
    rule: object
    defeater_resp: object           # enclosing Defeater.response or None
    in_alternative_head: bool       # this Occ is the `occ` of a Response with `otherwise`


def _occ_window(node) -> Tuple[int, int, Optional[Tuple[int, int]]]:
    lim = getattr(node, "limit", None)
    if lim is None:
        return (0, -1, None) if getattr(node, "inf", None) else (0, 0, None)
    e = _time_value_to_seconds(lim.end)
    s = _time_value_to_seconds(lim.start) if getattr(lim, "start", None) else 0
    if e is None or s is None:
        raise ValueError(
            f"non-constant deadline in rule {getattr(node, 'parent', None)}")
    return s, e, (lim._tx_position, lim._tx_position_end)


def _scan(model):
    occs: List[_Occ] = []
    rules = model.ruleBlock.rules if getattr(model, "ruleBlock", None) else []

    def walk(node, rule, defeater_resp):
        if node is None:
            return
        cls = type(node).__name__
        if cls == "Occ":
            s, e, span = _occ_window(node)
            occs.append(_Occ(node, bool(node.neg), s, e, span, rule,
                             defeater_resp, False))
            return
        if cls == "Defeater":
            walk(getattr(node, "response", None), rule, node.response)
            return
        if cls in ("Response", "InnerResponse"):
            occ = node.occ
            s, e, span = _occ_window(occ)
            occs.append(_Occ(occ, bool(occ.neg), s, e, span, rule, defeater_resp,
                             getattr(node, "alternative", None) is not None))
            walk(getattr(node, "alternative", None), rule, defeater_resp)
            walk(getattr(node, "nd", None), rule, defeater_resp)
            for d in getattr(node, "defeater", None) or []:
                walk(d, rule, defeater_resp)
            return
        for attr in ("head", "next", "response"):
            walk(getattr(node, attr, None), rule, defeater_resp)

    for r in rules:
        walk(getattr(r, "response", None), r, None)

    durations: List[Tuple[int, int, int]] = []
    rels = []
    rb = getattr(model, "relBlock", None)
    for rel in (getattr(rb, "relations", None) or []):
        rels.append(rel)
        if type(rel).__name__ == "TimedEM":
            d = rel.duration
            secs = _time_value_to_seconds(d)
            if secs is None:
                raise ValueError("non-constant `for` duration")
            durations.append((d._tx_position, d._tx_position_end, secs))
    return occs, durations, rels


def _parse(spec_text: str):
    import sleecRealizibilityCheck as _rlz
    _rlz._reset_sleecnorm_state()
    from sleecParser import parse_sleec
    return parse_sleec(spec_text, read_file=False)[0]


# ---------------------------------------------------------------------------
# Unit
# ---------------------------------------------------------------------------

@dataclass
class UnitInfo:
    g: int
    reason: str
    constants: List[int] = field(default_factory=list)
    blockers: List[str] = field(default_factory=list)   # non-empty => g forced to 1

    def divisors_desc(self) -> List[int]:
        return sorted({d for d in range(1, self.g + 1) if self.g % d == 0}, reverse=True)


def compute_time_unit(spec_text: str, rule_names: Optional[Set[str]] = None) -> UnitInfo:
    """gcd of every deadline bound (start and end) and every `for` duration.

    `rule_names` restricts the scan to one decomposition component's rules.
    Constructs whose polarity is not read off the `not` keyword (a timed
    negative primary with `otherwise`) block scaling: g = 1 with a reason.
    """
    try:
        model = _parse(spec_text)
        occs, durations, _rels = _scan(model)
    except ValueError as exc:
        return UnitInfo(1, "not scalable", [], [str(exc)])

    consts: List[int] = []
    blockers: List[str] = []
    for o in occs:
        if rule_names is not None and getattr(o.rule, "name", None) not in rule_names:
            continue
        if o.neg and o.in_alternative_head and o.limit_span is not None:
            blockers.append(
                f"rule {getattr(o.rule, 'name', '?')}: `not X within ... otherwise` "
                "anchors the alternative on the first violation; polarity not "
                "derivable from the `not` keyword")
        for c in (o.start, o.end):
            if c > 0:
                consts.append(c)
    consts.extend(d for _, _, d in durations if d > 0)
    if blockers:
        return UnitInfo(1, "not scalable", sorted(set(consts)), blockers)
    if not consts:
        return UnitInfo(1, "no positive time constants", [], [])
    g = reduce(gcd, consts)
    return UnitInfo(g, f"gcd of {sorted(set(consts))}", sorted(set(consts)), [])


# ---------------------------------------------------------------------------
# Rewrite
# ---------------------------------------------------------------------------

_STRICT_EVENT_RELS = {"happenBefore", "mutualExclusive"}


def rewrite(spec_text: str, g: int, mode: str) -> str:
    """Return the spec text with all constants divided by g (tight), or the
    loose variant (negative windows shrunk by one unit per side, strict
    relations dropped). g must divide every constant (see compute_time_unit).
    """
    if mode not in ("tight", "loose"):
        raise ValueError(f"mode must be 'tight' or 'loose', got {mode!r}")
    if g == 1:
        return spec_text
    model = _parse(spec_text)
    occs, durations, rels = _scan(model)

    edits: List[Tuple[int, int, str]] = []
    deletions: List[Tuple[int, int]] = []

    def window_text(s: int, e: int) -> str:
        return f"within {e} seconds" if s == 0 else f"within [{s} seconds, {e} seconds]"

    for o in occs:
        if o.end < 0:                          # eventually: unit-invariant
            continue
        if (o.start % g) or (o.end % g):
            raise ValueError(f"{g} does not divide window [{o.start}, {o.end}]")
        s, e = o.start // g, o.end // g
        if o.neg and mode == "loose":
            s, e = s + 1, e - 1
            if s > e:                          # window vanished: drop the obligation
                if o.defeater_resp is not None:
                    r = o.defeater_resp
                    then_pos = spec_text.rfind("then", 0, r._tx_position)
                    deletions.append((then_pos, r._tx_position_end))
                else:
                    deletions.append((o.rule._tx_position, o.rule._tx_position_end))
                continue
        if o.limit_span is None:
            if s == 0 and e == 0:
                continue
            ev_end = o.node.event._tx_position_end
            edits.append((ev_end, ev_end, " " + window_text(s, e)))
        else:
            edits.append((*o.limit_span, window_text(s, e)))

    for pos, pos_end, secs in durations:
        if secs % g:
            raise ValueError(f"{g} does not divide `for` duration {secs}")
        edits.append((pos, pos_end, f"{secs // g} seconds"))

    if mode == "loose":
        for rel in rels:
            cls = type(rel).__name__
            if (cls == "EventRel" and getattr(rel, "rel", None) in _STRICT_EVENT_RELS) \
                    or cls == "UntilEM":
                deletions.append((rel._tx_position, rel._tx_position_end))

    edits = [ed for ed in edits
             if not any(a <= ed[0] and ed[1] <= b for a, b in deletions)]
    edits.extend((a, b, "") for a, b in deletions)
    edits.sort(key=lambda x: x[0], reverse=True)
    out = spec_text
    for pos, pos_end, rep in edits:
        out = out[:pos] + rep + out[pos_end:]
    return out


# ---------------------------------------------------------------------------
# Traces
# ---------------------------------------------------------------------------

def stretch_trace(trace: dict, g: int) -> dict:
    """Unit-g trace -> second-resolution trace: env events at steps
    1, 1+g, 1+2g, ...; measures held constant inside each unit."""
    per_step = []
    for step in trace["per_step"]:
        k = step["t"] - 1
        for j in range(g):
            per_step.append({
                "t": k * g + 1 + j,
                "events": set(step["events"]) if j == 0 else set(),
                "measures": dict(step["measures"]),
            })
    out = dict(trace)
    out["N"] = trace["N"] * g
    out["per_step"] = per_step
    return out


# ---------------------------------------------------------------------------
# Bound
# ---------------------------------------------------------------------------

def b_max_at_unit(spec_text: str, g: int) -> dict:
    """compute_b_max on the tight rewrite at unit g (values in units)."""
    import sleecRealizibilityCheck as _rlz
    _rlz._reset_sleecnorm_state()
    from SleecNorm import parse_sleec_norm
    from compute_max_bound import compute_b_max
    _m, nrs, _am, _ac, _og, _c, rels = parse_sleec_norm(
        rewrite(spec_text, g, "tight"), read_file=False)
    return compute_b_max(nrs, rels)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

@dataclass
class TraceOutcome:
    g: int
    N: int
    trace: dict
    loose: str                      # realizable | unrealizable | inconclusive
    tight: Optional[str]            # None when loose already decided
    status: str                     # unrealizable | realizable | undecided | inconclusive
    verdict: object = None          # RealizabilityVerdict of the deciding check
    hint: object = None             # sleec_slot_hint.SlotHint when undecided and diagnosed


@dataclass
class UnitRunResult:
    g: int                          # unit at which the run stopped
    status: str                     # unrealizable | realizable | inconclusive
    outcomes: List[TraceOutcome]    # every trace examined, all units
    units_tried: List[int]
    unit_info: UnitInfo
    exhausted: bool = False         # the sampler ran out of traces at the final unit

    @property
    def final_horizon(self) -> int:
        """Horizon in units of the final unit (covered seconds / g)."""
        return self.outcomes[-1].N if self.outcomes else 0

    @property
    def qualifier(self) -> str:
        if self.status == "realizable" and self.g > 1:
            return f"against environments aligned to {self.g}-second units"
        return ""


def _run_checker(spec_text: str, trace: dict, N: int, *, mode: str,
                 record_proof: bool, verbose: bool):
    import sleecRealizibilityCheck as srlc
    model = _parse(spec_text)
    checker = srlc.RealizabilityChecker(model, N=N, model_str=spec_text, mode=mode,
                                        decompose=False, record_proof=record_proof)
    if verbose:
        return checker.check(trace, verbose=True)
    with contextlib.redirect_stdout(io.StringIO()):
        return checker.check(trace, verbose=False)


def check_trace_at_unit(spec_text: str, trace: dict, N: int, g: int, *,
                        mode: str = "strong", record_proof: bool = False,
                        verbose: bool = False, want_tight: bool = True,
                        diagnose: bool = False, gcd: Optional[int] = None) -> TraceOutcome:
    """Loose first; tight only if loose is SAT and `want_tight`. g == 1 is the
    plain check. With want_tight=False a loose SAT is reported as status
    "loose-sat" (no verdict at this horizon; used below the certification
    ceiling, where only a loose UNSAT can stop the search). With diagnose=True
    an undecided outcome carries a SlotHint naming the next unit to try."""
    if g == 1:
        v = _run_checker(spec_text, trace, N, mode=mode, record_proof=record_proof,
                         verbose=verbose)
        return TraceOutcome(1, N, trace, v.status, v.status, v.status, v)
    loose = rewrite(spec_text, g, "loose")
    vl = _run_checker(loose, trace, N, mode=mode, record_proof=record_proof,
                      verbose=verbose)
    if vl.status == "unrealizable":
        return TraceOutcome(g, N, trace, "unrealizable", None, "unrealizable", vl)
    if vl.status == "inconclusive":
        return TraceOutcome(g, N, trace, "inconclusive", None, "inconclusive", vl)
    if not want_tight:
        return TraceOutcome(g, N, trace, "realizable", None, "loose-sat", vl)
    tight = rewrite(spec_text, g, "tight")
    vt = _run_checker(tight, trace, N, mode=mode, record_proof=False, verbose=verbose)
    if vt.status == "realizable":
        return TraceOutcome(g, N, trace, "realizable", "realizable", "realizable", vt)
    if vt.status == "inconclusive":
        return TraceOutcome(g, N, trace, "realizable", "inconclusive", "inconclusive", vt)
    hint = None
    if diagnose:
        hint = diagnose_undecided(spec_text, trace, N, g, gcd or g, mode=mode, verbose=verbose)
    return TraceOutcome(g, N, trace, "realizable", "unrealizable", "undecided", vt, hint)


def diagnose_undecided(spec_text: str, trace: dict, N: int, g: int, gcd: int, *,
                       mode: str = "strong", verbose: bool = False):
    """Re-run the tight check with proof recording to get its culprit rules,
    then ask sleec_slot_hint which unit gives every culprit window enough
    admissible slots. Returns a SlotHint; never raises."""
    import sleec_slot_hint as sh
    try:
        tight = rewrite(spec_text, g, "tight")
        vt = _run_checker(tight, trace, N, mode=mode, record_proof=True, verbose=False)
        culprits = set(vt.culprit_rules) if vt.culprit_rules else None
        return sh.suggest_unit(spec_text, trace, g, gcd, culprits)
    except Exception as exc:               # diagnosis is advisory only
        if verbose:
            print(f"[normalize-time] slot diagnosis failed: {type(exc).__name__}: {exc}",
                  file=sys.stderr)
        cands = [d for d in range(g - 1, 0, -1) if gcd % d == 0]
        return sh.SlotHint(g, cands[0] if cands else 1, "diagnosis unavailable; next divisor")


def _sampler(spec_text: str, N: int, *, legacy: bool, verbose: bool):
    import sleecRealizibilityCheck as srlc
    model = _parse(spec_text)
    cls = srlc.TraceSampler if legacy else srlc.AbstractTraceSampler
    return cls(model, N, verbose=verbose)


def bounded_unit_check(spec_text: str, N: int, *, units: Optional[List[int]] = None,
                       k: int = 1, mode: str = "strong", record_proof: bool = False,
                       legacy_sampler: bool = False, verbose: bool = False,
                       on_trace=None, jump: bool = True) -> UnitRunResult:
    """Bounded check at horizon N (in units). Starts at the gcd (or the first
    pinned unit) and refines until a trace is UNREALIZABLE, or every sampled
    trace is REALIZABLE at one unit, or g = 1 is reached.

    With `jump` (default) an undecided unit is diagnosed (sleec_slot_hint) and
    the next unit is the coarsest divisor at which every culprit window has
    enough admissible slots; otherwise the next smaller divisor. `units` pins
    the sequence instead. `on_trace(outcome, index)` is called after each
    trace for reporting.
    """
    info = compute_time_unit(spec_text)
    pinned = list(units) if units else None
    outcomes: List[TraceOutcome] = []
    tried: List[int] = []
    g = pinned.pop(0) if pinned else info.g
    while True:
        if info.g % g:
            raise ValueError(f"unit {g} does not divide the spec's gcd {info.g}")
        tried.append(g)
        # N stays the number of steps at every unit; the covered span (N*g
        # seconds) shrinks as g is refined, and the summary line prints it.
        sample_spec = rewrite(spec_text, g, "tight")
        sampler = _sampler(sample_spec, N, legacy=legacy_sampler, verbose=verbose)
        unit_statuses: List[str] = []
        hints = []
        exhausted = False
        for i in range(1, k + 1):
            trace = sampler.next_trace()
            if trace is None:
                exhausted = True
                break
            oc = check_trace_at_unit(spec_text, trace, N, g, mode=mode,
                                     record_proof=record_proof, verbose=verbose,
                                     diagnose=jump and g > 1, gcd=info.g)
            outcomes.append(oc)
            unit_statuses.append(oc.status)
            if oc.hint is not None:
                hints.append(oc.hint)
            if on_trace is not None:
                on_trace(oc, i)
            if oc.status == "unrealizable":
                return UnitRunResult(g, "unrealizable", outcomes, tried, info)
            if i < k and not sampler.block(trace):
                exhausted = True
                break
        if not unit_statuses:
            return UnitRunResult(g, "realizable", outcomes, tried, info, True)
        if all(s == "realizable" for s in unit_statuses):
            return UnitRunResult(g, "realizable", outcomes, tried, info, exhausted)
        if g == 1:
            return UnitRunResult(1, "inconclusive", outcomes, tried, info, exhausted)
        # undecided (or inconclusive) at this unit: pick the next unit.
        if pinned:
            g = pinned.pop(0)
        elif hints:
            g = min(h.g_next for h in hints)      # every culprit window must fit
        else:
            g = next((d for d in info.divisors_desc() if d < g), 1)
    


# ---------------------------------------------------------------------------
# Escalation search (auto-bound) at a unit
# ---------------------------------------------------------------------------

def escalation_search(spec_text: str, *, args, label_prefix: str = "") -> dict:
    """Unit-aware counterpart of sleecRealizibilityCheck._search_one.

    For each unit g (descending divisors): horizons start at T_max/g and
    double; every horizon runs the loose check (UNSAT => UNREALIZABLE, final);
    at the ceiling B_max(g) the tight check certifies REALIZABLE for g-aligned
    environments. An undecided certification step refines g. The returned
    dict has the same keys as _search_one plus `unit`.
    """
    info = compute_time_unit(spec_text)
    pinned = isinstance(args.time_unit, int)
    g = args.time_unit if pinned else info.g
    result = {"verdict": "INCONCLUSIVE", "horizon": 0, "iters": 0,
              "T_max": None, "B_max": None, "unit": g}
    total_iters = 0
    while True:
        if info.g % g:
            raise ValueError(f"unit {g} does not divide the spec's gcd {info.g}")
        next_unit = None
        r = b_max_at_unit(spec_text, g)
        has_eventually = r["has_eventually"]
        T_max = r["T_max"] if not has_eventually else 1
        B_max = r["b_max"]
        if args.max_horizon is not None:
            ceiling, ceiling_label = args.max_horizon, f"--max-horizon={args.max_horizon}"
        elif has_eventually:
            ceiling, ceiling_label = 1000, "default cap (`eventually`, no finite B_max)"
        else:
            ceiling, ceiling_label = B_max, "B_max(g)"
        B = max(int(T_max), 1)
        if not args.quiet:
            bstr = "infinity" if has_eventually else f"{B_max:,}"
            print(f"{label_prefix}unit g={g}s: T_max={T_max} units, B_max(g)={bstr} units"
                  f"{'' if has_eventually else f' = {B_max * g:,} s'}, "
                  f"ceiling={ceiling:,} ({ceiling_label}), start={B}, "
                  f"max iters={args.max_iters}")
        tight_spec = rewrite(spec_text, g, "tight")
        iters = 0
        last_real_at = None
        undecided_at_ceiling = False
        while iters < args.max_iters:
            if B > ceiling:
                B = ceiling
            iters += 1
            total_iters += 1
            try:
                sampler = _sampler(tight_spec, B, legacy=args.legacy_sampler, verbose=False)
            except Exception as exc:
                if type(exc).__name__ == "EventClassificationError":
                    from sleec_event_classification import format_conflicts
                    print(f"{label_prefix}ABORT: event classification conflicts",
                          file=sys.stderr)
                    print(format_conflicts(exc.classification), file=sys.stderr)
                    return dict(result, verdict="ERROR", horizon=B, iters=total_iters,
                                T_max=T_max, B_max=B_max, unit=g)
                raise
            trace = sampler.next_trace()
            if trace is None:
                if not args.quiet:
                    print(f"{label_prefix}  iter {iters:2d}  N={B:,} units"
                          f"  -> empty trace (REAL by vacuity)")
                last_real_at = B
                if B == ceiling:
                    break
                B *= 2
                continue
            mode = "weak" if args.weak else "strong"
            try:
                oc = check_trace_at_unit(spec_text, trace, B, g, mode=mode,
                                         want_tight=(B >= ceiling),
                                         diagnose=(B >= ceiling and g > 1), gcd=info.g)
            except Exception as exc:
                if type(exc).__name__ == "RelationClassificationError":
                    print(f"{label_prefix}ABORT: relation classification conflict",
                          file=sys.stderr)
                    print(exc, file=sys.stderr)
                    return dict(result, verdict="ERROR", horizon=B, iters=total_iters,
                                T_max=T_max, B_max=B_max, unit=g)
                raise
            if not args.quiet:
                tight_s = f", tight {oc.tight.upper()}" if oc.tight else ""
                print(f"{label_prefix}  iter {iters:2d}  N={B:,} units = {B * g:,} s"
                      f"  -> loose {oc.loose.upper()}{tight_s}")
            if oc.status == "unrealizable":
                return dict(result, verdict="UNREALIZABLE", horizon=B, iters=total_iters,
                            T_max=T_max, B_max=B_max, unit=g)
            if oc.status == "inconclusive":
                return dict(result, verdict="INCONCLUSIVE", horizon=B, iters=total_iters,
                            T_max=T_max, B_max=B_max, unit=g)
            if oc.status == "undecided":
                undecided_at_ceiling = True
                next_unit = oc.hint.g_next if oc.hint is not None else None
                if not args.quiet and oc.hint is not None:
                    print(f"{label_prefix}  slot diagnosis: {oc.hint.reason}")
                break
            if oc.status == "loose-sat":
                # Below the ceiling only a loose UNSAT can decide; escalate.
                B *= 2
                continue
            last_real_at = B
            if B == ceiling:
                break
            B *= 2
        result.update(horizon=last_real_at or B, iters=total_iters,
                      T_max=T_max, B_max=B_max, unit=g)
        if not has_eventually and last_real_at is not None and last_real_at >= B_max:
            return dict(result, verdict="REALIZABLE")
        if undecided_at_ceiling and g > 1 and not pinned:
            g = next_unit or next((d for d in info.divisors_desc() if d < g), 1)
            if not args.quiet:
                print(f"{label_prefix}  undecided at unit {result['unit']}s; refining to {g}s")
            continue
        return dict(result, verdict="INCONCLUSIVE")


# ---------------------------------------------------------------------------
# Decomposition into component spec texts (shared by the CLI paths)
# ---------------------------------------------------------------------------

def component_spec_texts(spec_text: str) -> List[Tuple[str, int, int]]:
    """[(component_spec_text, n_rules, n_relations)] via tools/decompose_to_sleec.

    Note: a component's text carries the whole source rule of each of its
    normalized branches (the strong-mode encoder works per source rule), so
    components may share rules. Sound: each component is a sub-spec.
    """
    import sleecRealizibilityCheck as _rlz
    _rlz._reset_sleecnorm_state()
    from SleecNorm import parse_sleec_norm
    from sleec_decompose import decompose_with_relations
    from sleec_event_classification import classify_events_with_annotations
    model_n, nrs, _am, _ac, og_rules, _c, relations = parse_sleec_norm(spec_text, read_file=False)
    ec = classify_events_with_annotations(model_n)
    decomp = decompose_with_relations(nrs, og_rules, relations, ec)
    _rlz._reset_sleecnorm_state()
    from sleecParser import parse_sleec
    model_full = parse_sleec(spec_text, read_file=False)[0]
    dts = _rlz._load_decompose_module()
    out = []
    for comp in decomp.components:
        text = dts._build_component_spec(
            model=model_full, spec_text=spec_text, component=comp,
            global_relation_indices=decomp.global_relation_indices,
            relations=relations, normalized_rules=nrs)
        out.append((text, len(comp.rule_indices), len(comp.relation_indices)))
    return out
