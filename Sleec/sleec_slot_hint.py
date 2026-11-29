"""Slot diagnosis for an undecided time-unit check.

When the loose rewrite is realizable and the tight rewrite is not at unit g,
the cause is that some positive obligation has no admissible slot left in
its window once the rules force other events into or around it. This
module reads that off the normalized rules of the tight check's culprit set
together with the sampled trace, predicts for each smaller unit h whether
tight can be realizable at all, and returns the coarsest such h. Soundness
of the reported verdicts never depends on which units are tried
(README_realizability.md, "Time unit"); this module only picks the next
unit, and a wrong pick costs rounds, not correctness.

Model (seconds; every unit divides the gcd of the spec's constants)
-------------------------------------------------------------------
Steps of the sampled trace at unit g start at seconds 1, g+1, 2g+1, ...
At unit h a second s lies in slot floor((s-1)/h) + 1.

Forced occurrences. An environment event occurs at the first second of
each step the trace places it. A system event X occurs at second z when a
culprit obligation `when T then X` with no deadline fires at z (T an
environment event at z, or itself forced at z; the obligation's condition
is evaluated on the step's measures and must not be false). One level of
such forcing is followed.

Windows. A culprit positive obligation `when T then X within [0, w]` that
fires at a forced or environment occurrence of T at second s0 opens the
window [s0, s0 + w] for X. Obligations with the same T, w and s0 share one
window; its heads are their X's.

Blocked slots of a head X in a window, at unit h: every slot meeting
[z, z+d] for a culprit negative obligation `when Z then not X within [0, d]`
and a forced occurrence of Z at z; and every slot meeting [m-d, m] for a
culprit negative obligation `when X then not Y within [0, d]` and a forced
occurrence of Y at m.

Precede edges. Y -> X for a culprit negative obligation
`when X then not Y within [0, d]` with d >= w and X, Y heads of the same
window: Y at or after X inside the window lies in X's forbid interval.

The culprit windows are *jointly satisfiable at h* when every head of every
window can be given a slot of its window such that (i) no head sits in one
of its blocked slots, (ii) Y is strictly before X for every precede edge
Y -> X of a window, and (iii) for every culprit negative obligation
`when Z then not Y within [0, d]` and every pair of heads Z (slot sz) and Y
(slot sy) from any windows, not sz <= sy <= sz + d/h. Heads of different
windows may share a slot (one occurrence can serve both windows). This is a
finite constraint problem, decided with z3.

Lemma (necessity). Let tau be the sampled trace at unit g and h a unit
dividing the gcd. If the culprit windows are not jointly satisfiable at h,
then the tight rewrite at unit h is unrealizable on stretch_h(tau).
Proof. In tight at h every constant is divided by h and stretch_h(tau)
places each environment event at the first second of its step, so the
forced occurrences above happen at the slots of their seconds. Any system
schedule for tight contains, for every window, an occurrence of each head
inside the window; pick one per (window, head) and let it be the head's
slot. (i): a forced Z at slot sz with `not X within d` forbids X at slots
[sz, sz + d/h], exactly the slots meeting [z, z+d]; a forced Y at slot sm
with `when X then not Y within d` forbids X at [sm - d/h, sm], exactly the
slots meeting [m-d, m]. (iii): the chosen Z occurrence at sz forbids every
Y at [sz, sz + d/h]. (ii) is the case of (iii) with d/h >= w/h: X at sx
forbids Y at every window slot at or after sx, so Y is strictly before X.
So the chosen slots satisfy (i)-(iii): the windows are jointly satisfiable.
Contrapositive gives the claim. QED

Corollary. No unit skipped by the rule below could have produced a tight
REALIZABLE on the stretched trace, so no certificate is lost by skipping.
In the escalation search certification at h happens at horizon B_max(h),
not at the stretched trace's horizon; a correct certificate at h would, by
the Completeness Theorem, make the spec realizable at every horizon, which
the unrealizable stretched trace contradicts. So Lemma + Completeness
Theorem: no skipped unit is correctly certifiable.
A skipped unit might have produced a loose UNREALIZABLE earlier. The retry
keeps N as the number of steps, so at unit h it covers N*h seconds, less
than the N*g seconds the skipped unit covered; a conflict that needs the
longer span is not found by the retry at this N. The retry samples a fresh
trace at the new unit, so the lemma speaks about stretch_h(tau), not about
the trace the retry draws.

Rule for the next unit
----------------------
    g_next = the largest divisor h of the gcd with h < g such that the
             windows of ALL rules are jointly satisfiable at h;  1 if none.
The culprit set (from the tight check's UNSAT core) is used to name the
window in the explanation; the prediction uses every rule, because the
core was minimised at unit g and a rule outside it may bite at a finer
unit. Adding rules adds constraints, so the lemma still applies.
If the model finds no shortage at g itself (a shape it does not follow,
e.g. a deeper cascade), it steps to the next smaller divisor.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set, Tuple

Blocker = Tuple[int, int, str, str]      # (lo_second, hi_second, event, rule)


@dataclass
class Window:
    rule: str
    trigger: str
    s0: int                                  # first second of the window
    w: int                                   # seconds
    heads: List[str]
    edges: List[Tuple[str, str]]             # (Y, X): Y strictly before X
    blockers: Dict[str, List[Blocker]]       # head -> forbidden second intervals

    def slots(self, h: int) -> List[int]:
        return list(range(_slot(self.s0, h), _slot(self.s0 + self.w, h) + 1))

    def blocked_slots(self, head: str, h: int) -> Set[int]:
        out: Set[int] = set()
        for lo, hi, _ev, _r in self.blockers.get(head, []):
            lo = max(lo, 1)
            out.update(range(_slot(lo, h), _slot(hi, h) + 1))
        return out

    def k(self) -> int:
        return _longest_path(self.heads, self.edges)


Neg = Tuple[str, str, int, str]            # (Z, Y, d, rule): when Z then not Y within d


def jointly_satisfiable(windows: List[Window], negs: List[Neg], h: int) -> bool:
    """Constraints (i)-(iii) of the module docstring, decided with z3."""
    import z3
    sol = z3.Solver()
    var: Dict[Tuple[int, str], z3.ArithRef] = {}
    for i, wd in enumerate(windows):
        slots = wd.slots(h)
        for x in wd.heads:
            v = z3.Int(f"s_{i}_{x}")
            var[(i, x)] = v
            sol.add(v >= slots[0], v <= slots[-1])
            for b in wd.blocked_slots(x, h):                     # (i)
                sol.add(v != b)
        for y, x in wd.edges:                                    # (ii)
            sol.add(var[(i, y)] < var[(i, x)])
    by_event: Dict[str, List[z3.ArithRef]] = {}
    for (i, x), v in var.items():
        by_event.setdefault(x, []).append(v)
    for z, y, d, _rule in negs:                                  # (iii)
        for vz in by_event.get(z, []):
            for vy in by_event.get(y, []):
                if vz is vy:
                    continue
                sol.add(z3.Not(z3.And(vz <= vy, vy <= vz + d // h)))
    return sol.check() == z3.sat


@dataclass
class SlotHint:
    g: int
    g_next: int
    reason: str
    windows: List[Window] = field(default_factory=list)


def _slot(second: int, h: int) -> int:
    return (second - 1) // h + 1


def _seconds(term) -> Optional[int]:
    try:
        return int(str(term))
    except (TypeError, ValueError):
        return None


def _topo(nodes: List[str], edges: List[Tuple[str, str]]) -> Optional[List[str]]:
    indeg = {n: 0 for n in nodes}
    succ: Dict[str, List[str]] = {n: [] for n in nodes}
    for y, x in edges:
        if y in indeg and x in indeg:
            succ[y].append(x)
            indeg[x] += 1
    ready = sorted(n for n in nodes if indeg[n] == 0)
    out: List[str] = []
    while ready:
        n = ready.pop(0)
        out.append(n)
        for m in succ[n]:
            indeg[m] -= 1
            if indeg[m] == 0:
                ready.append(m)
        ready.sort()
    return out if len(out) == len(nodes) else None


def _longest_path(nodes: List[str], edges: List[Tuple[str, str]]) -> int:
    order = _topo(nodes, edges)
    if order is None:
        return len(nodes)
    succ: Dict[str, List[str]] = {n: [] for n in nodes}
    for y, x in edges:
        succ[y].append(x)
    depth = {n: 1 for n in nodes}
    for n in reversed(order):
        depth[n] = 1 + max((depth[m] for m in succ[n]), default=0)
    return max(depth.values(), default=1)


# ---------------------------------------------------------------------------
# Conditions on a trace step
# ---------------------------------------------------------------------------

def _eval_cond(cond, measures: dict) -> Optional[bool]:
    """Normalized condition (SleecNorm Prop algebra) on a step's measures.
    None when a term is not understood; callers treat None as 'may hold'."""
    if cond is True or cond is None:
        return True
    if cond is False:
        return False
    cls = type(cond).__name__
    try:
        if cls == "BoolMeasure":
            v = measures.get(cond.var)
            return None if v is None else bool(v)
        if cls == "Negation":
            r = _eval_cond(cond.expr, measures)
            return None if r is None else not r
        if cls == "BinaryLogic":
            l, r = _eval_cond(cond.left, measures), _eval_cond(cond.right, measures)
            if l is None or r is None:
                return None
            return (l and r) if str(cond.op) == "and" else (l or r)
        if cls == "BinaryComparison":
            l, r = _eval_term(cond.left, measures), _eval_term(cond.right, measures)
            if l is None or r is None:
                return None
            return {"<": l < r, "<=": l <= r, ">": l > r, ">=": l >= r,
                    "=": l == r, "<>": l != r}.get(str(cond.op))
    except Exception:
        return None
    return None


def _eval_term(term, measures: dict):
    cls = type(term).__name__
    if cls == "Constant":
        return term.val
    if cls == "NATMeasure":
        v = measures.get(term.var)
        if v is None or isinstance(v, bool):
            return None
        if isinstance(v, str):
            try:
                from sleecParser import scalar_type
                return scalar_type.get(v)
            except Exception:
                return None
        return v
    if cls == "BinaryArithmetic":
        l, r = _eval_term(term.left, measures), _eval_term(term.right, measures)
        if l is None or r is None:
            return None
        return {"+": l + r, "-": l - r, "*": l * r}.get(str(term.op))
    return None


# ---------------------------------------------------------------------------
# Diagnosis
# ---------------------------------------------------------------------------

def diagnose(spec_text: str, trace: dict, g: int,
             culprit_rules: Optional[Set[str]] = None) -> Tuple[List[Window], List[Neg]]:
    import sleecRealizibilityCheck as _rlz
    _rlz._reset_sleecnorm_state()
    from SleecNorm import parse_sleec_norm
    _m, nrs, *_ = parse_sleec_norm(spec_text, read_file=False)

    measures_at: Dict[int, dict] = {st["t"]: st.get("measures", {}) for st in trace["per_step"]}

    def second_of(step: int) -> int:
        return (step - 1) * g + 1

    def step_of(second: int) -> int:
        return (second - 1) // g + 1

    # occurrences: event -> list of (second, source)
    occ: Dict[str, List[Tuple[int, str]]] = {}
    for st in trace["per_step"]:
        for ev in st.get("events", ()):
            occ.setdefault(ev, []).append((second_of(st["t"]), "trace"))

    # culprit obligations: (trigger, head, deadline, rule, condition)
    pos, neg = [], []
    for nr in nrs:
        name = getattr(nr.og_rule, "name", "?")
        if culprit_rules is not None and name not in culprit_rules:
            continue
        trig = nr.triggering_event.expr
        for cobg in nr.oc.obligations:
            o = cobg.obligation
            tw = o.deadline
            if tw.is_inf():
                continue
            end, start = _seconds(tw.end), _seconds(tw.start)
            if end is None or start is None or start != 0 or end < 0:
                continue
            (neg if o.head.neg else pos).append((trig, o.head.expr, end, name, cobg.condition))

    def fires_at(trig: str, cond) -> List[Tuple[int, str]]:
        # A condition the evaluator does not understand counts as NOT fired:
        # fewer forced occurrences and windows keep the lemma valid.
        return [(z, src) for z, src in occ.get(trig, [])
                if _eval_cond(cond, measures_at.get(step_of(z), {})) is True]

    # one level of instantaneous forcing (system heads with no deadline)
    for trig, x, w, rule, cond in pos:
        if w == 0:
            for z, _src in fires_at(trig, cond):
                occ.setdefault(x, []).append((z, rule))

    # windows: (trigger, w, s0) -> head -> rule
    grouped: Dict[Tuple[str, int, int], Dict[str, str]] = {}
    for trig, x, w, rule, cond in pos:
        for s0, _src in fires_at(trig, cond):
            grouped.setdefault((trig, w, s0), {})[x] = rule

    windows: List[Window] = []
    for (trig, w, s0), heads in grouped.items():
        head_set = set(heads)
        edges = [(y, z) for z, y, d, _r, _c in neg if z in head_set and y in head_set and d >= w]
        blockers: Dict[str, List[Blocker]] = {x: [] for x in head_set}
        for z, y, d, rule, cond in neg:
            if y in head_set:                       # forced Z blocks head y at [z, z+d]
                for zs, _src in fires_at(z, cond):
                    blockers[y].append((zs, zs + d, z, rule))
            if z in head_set:                       # forced Y blocks head z at [m-d, m]
                for m, _src in occ.get(y, []):
                    blockers[z].append((m - d, m, y, rule))
        windows.append(Window(heads[next(iter(heads))], trig, s0, w, sorted(head_set),
                              edges, blockers))
    negs: List[Neg] = [(z, y, d, rule) for z, y, d, rule, _c in neg]
    return windows, negs


def _divisors_desc(n: int) -> List[int]:
    return sorted({d for d in range(1, n + 1) if n % d == 0}, reverse=True)


def suggest_unit(spec_text: str, trace: dict, g: int, gcd: int,
                 culprit_rules: Optional[Set[str]] = None) -> SlotHint:
    """Next unit after an undecided result at unit g (see module docstring)."""
    # The explanation names the culprit windows; the prediction uses every
    # rule's windows, since the core was computed at g and rules outside it
    # may bite at finer units. More constraints only strengthen the lemma's
    # hypothesis, so the prediction stays sound.
    culprit_windows, _ = diagnose(spec_text, trace, g, culprit_rules)
    windows, negs = diagnose(spec_text, trace, g, None)
    shown = culprit_windows or windows
    if not windows or jointly_satisfiable(windows, negs, g):
        cands = [d for d in _divisors_desc(gcd) if d < g]
        return SlotHint(g, cands[0] if cands else 1,
                        "no slot shortage among the windows in this model; "
                        "stepping to the next smaller divisor", shown)
    for h in _divisors_desc(gcd):
        if h < g and jointly_satisfiable(windows, negs, h):
            return SlotHint(g, h, _explain(shown, g, h), shown)
    return SlotHint(g, 1, _explain(shown, g, 1), shown)


def _explain(windows: List[Window], g: int, h: int) -> str:
    wd = windows[0]
    k = wd.k()
    what = (f"{k} ordered events ({' < '.join(_chain_order(wd))})" if k >= 2
            else f"event{'s' if len(wd.heads) > 1 else ''} {', '.join(wd.heads)}")
    blk = sorted({f"{ev} ({r})" for w in windows for bl in w.blockers.values() for _lo, _hi, ev, r in bl})
    blk_s = f"; blocked by {', '.join(blk)}" if blk else ""
    many = f" and {len(windows) - 1} more window(s)" if len(windows) > 1 else ""
    base = (f"window of {wd.w} s after {wd.trigger} at second {wd.s0} ({wd.rule}){many} must hold "
            f"{what}{blk_s}; no joint assignment of slots at {g} s")
    if h == 1:
        return base + "; none at any unit above 1 s, so only the unit 1 check can decide it"
    return base + f"; one exists at {h} s"


def _chain_order(wd: Window) -> List[str]:
    succ: Dict[str, List[str]] = {n: [] for n in wd.heads}
    for y, x in wd.edges:
        succ[y].append(x)
    best: List[str] = []

    def walk(n: str, path: List[str], seen: Set[str]):
        nonlocal best
        if len(path) > len(best):
            best = list(path)
        for m in succ[n]:
            if m not in seen:
                walk(m, path + [m], seen | {m})

    for n in wd.heads:
        walk(n, [n], {n})
    return best
