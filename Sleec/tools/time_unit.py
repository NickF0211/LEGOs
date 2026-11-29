#!/usr/bin/env python3
"""
time_unit.py — CLI and ground-truth experiment for the time-unit abstraction.

The engine lives in Sleec/sleec_time_unit.py (see its docstring for the two
rewrites and the soundness directions). The realizability CLI uses it via
``sleecRealizibilityCheck.py --normalize-time``. This tool exposes the pieces
and an experiment that checks the theorem empirically:

    python3 tools/time_unit.py SPEC.sleec --unit
    python3 tools/time_unit.py SPEC.sleec --rewrite tight|loose [-g G]
    python3 tools/time_unit.py SPEC.sleec --experiment --bounds 1 2 3 [--units 60 1]

--experiment: at each unit g and bound N, sample a max-triggering trace on the
tight spec, check loose and tight at N, then check the ORIGINAL spec on the
stretched trace at N*g seconds, and flag a VIOLATION if either sound direction
fails (loose UNSAT with original SAT, or tight SAT with original UNSAT). Exit
code 1 on any violation.
"""

from __future__ import annotations

import argparse
import contextlib
import io
import os
import sys
import time
from typing import List, Optional, Tuple

_HERE = os.path.dirname(os.path.abspath(__file__))
_SLEEC = os.path.dirname(_HERE)
_ANALYZER = os.path.join(os.path.dirname(_SLEEC), "Analyzer")
for _p in (_SLEEC, _ANALYZER):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import sleec_time_unit as tu  # noqa: E402


def _check(spec_text: str, trace: dict, N: int) -> Tuple[str, float]:
    import sleecRealizibilityCheck as srlc
    model = tu._parse(spec_text)
    t0 = time.time()
    with contextlib.redirect_stdout(io.StringIO()):
        v = srlc.RealizabilityChecker(model, N=N, model_str=spec_text).check(trace)
    return v.status, time.time() - t0


def experiment(spec_path: str, bounds: List[int], units: Optional[List[int]],
               ground_truth: bool = True) -> int:
    spec_text = open(spec_path).read()
    info = tu.compute_time_unit(spec_text)
    print(f"# {spec_path}: unit g = {info.g} s ({info.reason})")
    for b in info.blockers:
        print(f"#   not scalable: {b}")
    units = units or info.divisors_desc()
    bad = 0
    for g in units:
        if info.g % g:
            print(f"  skip g={g}: does not divide {info.g}")
            continue
        tight = tu.rewrite(spec_text, g, "tight")
        loose = tu.rewrite(spec_text, g, "loose")
        r = tu.b_max_at_unit(spec_text, g)
        bmax = None if r["has_eventually"] else r["b_max"]
        print(f"\n== g = {g} s   B_max(g) = "
              + (f"{bmax:,} units = {bmax * g:,} s" if bmax is not None else "infinity"))
        hdr = f"  {'N':>5} {'loose':>18} {'tight':>18} {'verdict @g':>28}"
        if ground_truth:
            hdr += f" {'original @N*g':>18}  check"
        print(hdr)
        for N in bounds:
            tau = tu._sampler(tight, N, legacy=False, verbose=False).next_trace()
            if tau is None:
                print(f"  {N:>5}  (no trace)")
                continue
            ls, lt = _check(loose, tau, N)
            ts, tt = _check(tight, tau, N)
            if ls == "unrealizable":
                verdict = "UNREALIZABLE"
            elif ts == "realizable":
                verdict = "REALIZABLE (g-aligned)"
            elif "inconclusive" in (ls, ts):
                verdict = "inconclusive"
            else:
                verdict = "undecided at g"
            line = f"  {N:>5} {ls:>12} {lt:4.1f}s {ts:>12} {tt:4.1f}s {verdict:>28}"
            if ground_truth:
                os_, ot = _check(spec_text, tu.stretch_trace(tau, g), N * g)
                ok = not (ls == "unrealizable" and os_ == "realizable") and \
                     not (ts == "realizable" and os_ == "unrealizable")
                bad += 0 if ok else 1
                line += f" {os_:>12} {ot:4.1f}s  {'ok' if ok else 'VIOLATION'}"
            print(line)
    return 1 if bad else 0


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("filename")
    ap.add_argument("--unit", action="store_true", help="print g and exit")
    ap.add_argument("--rewrite", choices=["tight", "loose"])
    ap.add_argument("-g", type=int, help="unit for --rewrite (default: gcd)")
    ap.add_argument("--experiment", action="store_true")
    ap.add_argument("--bounds", type=int, nargs="+", default=[1, 2, 3, 5])
    ap.add_argument("--units", type=int, nargs="+",
                    help="units to try (default: all divisors of g, descending)")
    ap.add_argument("--no-ground-truth", action="store_true",
                    help="skip the original-spec check at N*g")
    a = ap.parse_args(argv)
    text = open(a.filename).read()
    if a.unit:
        info = tu.compute_time_unit(text)
        print(f"{info.g}  # {info.reason}")
        for b in info.blockers:
            print(f"#   not scalable: {b}")
        return 0
    if a.rewrite:
        g = a.g or tu.compute_time_unit(text).g
        sys.stdout.write(tu.rewrite(text, g, a.rewrite))
        return 0
    if a.experiment:
        return experiment(a.filename, a.bounds, a.units,
                          ground_truth=not a.no_ground_truth)
    ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
