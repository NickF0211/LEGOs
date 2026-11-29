#!/usr/bin/env python3
"""Empirical check of the slot-necessity lemma in sleec_slot_hint.

For each (spec, horizon N): sample a trace tau at the gcd g, run tight at g with
proof recording to get the culprit set, then for every divisor h of g:
  predicted = jointly_satisfiable(culprit windows, h)
  actual    = tight at unit h on tau re-expressed at unit h (stretch by g/h)
The lemma says: not predicted => actual unrealizable. A row where the
prediction is "unsatisfiable" and tight is realizable is a VIOLATION.
Also reports whether the suggested g_next is the coarsest h with tight
realizable (the "no certificate skipped" corollary, tightness of the hint).

    python3 tools/validate_slot_hint.py [--bounds 1 2 3] SPEC...
"""
import argparse, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); SLEEC = os.path.dirname(HERE)
sys.path[:0] = [SLEEC, os.path.join(os.path.dirname(SLEEC), "Analyzer")]
import sleec_time_unit as tu
import sleec_slot_hint as sh


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("specs", nargs="+")
    ap.add_argument("--bounds", type=int, nargs="+", default=[1, 2])
    a = ap.parse_args(argv)
    violations = 0
    for path in a.specs:
        text = open(path).read()
        g = tu.compute_time_unit(text).g
        if g == 1:
            print(f"# {path}: g=1, skipped"); continue
        for N in a.bounds:
            tight_g = tu.rewrite(text, g, "tight")
            tau = tu._sampler(tight_g, N, legacy=False, verbose=False).next_trace()
            if tau is None:
                continue
            vt = tu._run_checker(tight_g, tau, N, mode="strong", record_proof=True, verbose=False)
            if vt.status != "unrealizable":
                print(f"# {path} N={N}: tight {vt.status} at g={g}; nothing to diagnose"); continue
            culprits = set(vt.culprit_rules)
            windows, negs = sh.diagnose(text, tau, g, culprits)
            hint = sh.suggest_unit(text, tau, g, g, culprits)
            print(f"\n# {os.path.basename(path)} N={N} g={g} culprits={sorted(culprits)} -> suggested {hint.g_next}")
            print(f"  {'h':>4} {'predicted':>12} {'tight@h':>13}  check")
            coarsest_real = None
            for h in sorted({d for d in range(1, g + 1) if g % d == 0}, reverse=True):
                pred = sh.jointly_satisfiable(windows, negs, h)
                tau_h = tu.stretch_trace(tau, g // h)
                t0 = time.time()
                v = tu._run_checker(tu.rewrite(text, h, "tight"), tau_h, N * (g // h),
                                    mode="strong", record_proof=False, verbose=False)
                ok = pred or v.status != "realizable"
                if not ok:
                    violations += 1
                if v.status == "realizable" and coarsest_real is None:
                    coarsest_real = h
                print(f"  {h:>4} {'satisfiable' if pred else 'unsat':>12} {v.status:>13}  "
                      f"{'ok' if ok else 'VIOLATION'} {time.time()-t0:.1f}s")
            if coarsest_real is None:
                tag = "(no unit realizes; hint 1 is right)" if hint.g_next == 1 else "(extra rounds)"
            elif coarsest_real == hint.g_next:
                tag = "(exact)"
            elif coarsest_real > hint.g_next:
                tag = "(hint finer than needed)"
            else:
                tag = "(hint too coarse: another undecided round, then re-diagnose)"
            print(f"  coarsest unit with tight realizable: {coarsest_real}; hint said {hint.g_next}  {tag}")
    print(f"\nviolations: {violations}")
    return 1 if violations else 0


if __name__ == "__main__":
    sys.exit(main())
