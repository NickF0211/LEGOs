"""Tests for the slot diagnosis (sleec_slot_hint.py) and its use in the unit
descent (sleec_time_unit.bounded_unit_check with jump=True).

Three layers:
  1. the model on hand-built windows (slots, blockers, edges, joint z3 check),
  2. the lemma against the checker: wherever the model says "unsatisfiable at
     h", the tight rewrite at h is unrealizable on the stretched trace,
  3. the descent jumps to the predicted unit and ends with the same verdict
     as the blind divisor walk.
"""

import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SLEEC = os.path.dirname(HERE)
for p in (SLEEC, os.path.join(os.path.dirname(SLEEC), "Analyzer")):
    if p not in sys.path:
        sys.path.insert(0, p)

import sleec_time_unit as tu   # noqa: E402
import sleec_slot_hint as sh   # noqa: E402


def _read(name):
    with open(os.path.join(SLEEC, name)) as f:
        return f.read()


def _undecided_setup(name, N):
    text = _read(name)
    g = tu.compute_time_unit(text).g
    tight = tu.rewrite(text, g, "tight")
    tau = tu._sampler(tight, N, legacy=False, verbose=False).next_trace()
    vt = tu._run_checker(tight, tau, N, mode="strong", record_proof=True, verbose=False)
    return text, g, tau, vt


# ---------------------------------------------------------------------------
# 1. the model
# ---------------------------------------------------------------------------

class TestWindowModel(unittest.TestCase):

    def test_slots_of_a_window(self):
        wd = sh.Window("R", "A", 1, 60, ["B"], [], {"B": []})
        self.assertEqual(wd.slots(60), [1, 2])
        self.assertEqual(wd.slots(30), [1, 2, 3])
        self.assertEqual(wd.slots(1), list(range(1, 62)))

    def test_chain_needs_k_slots(self):
        wd = sh.Window("R1", "A", 1, 60, ["B", "C", "D"], [("C", "B"), ("D", "C")],
                       {"B": [], "C": [], "D": []})
        self.assertEqual(wd.k(), 3)
        self.assertFalse(sh.jointly_satisfiable([wd], [], 60))   # 2 slots
        self.assertTrue(sh.jointly_satisfiable([wd], [], 30))    # 3 slots
        self.assertTrue(sh.jointly_satisfiable([wd], [], 1))

    def test_blocker_covering_whole_window(self):
        # `B within 60` with A at 1, `not B within 60` triggered by A at 1
        wd = sh.Window("R1", "A", 1, 60, ["B"], [], {"B": [(1, 61, "A", "R2")]})
        for h in (60, 30, 2, 1):
            self.assertFalse(sh.jointly_satisfiable([wd], [], h), h)

    def test_blocker_on_one_end_only(self):
        # window [1, 61], blocker covers [1, 30]: at 60 s slot 1 is blocked,
        # slot 2 (61..120) is free -> satisfiable
        wd = sh.Window("R1", "A", 1, 60, ["B"], [], {"B": [(1, 30, "Z", "Rz")]})
        self.assertTrue(sh.jointly_satisfiable([wd], [], 60))
        self.assertEqual(sorted(wd.blocked_slots("B", 60)), [1])
        self.assertEqual(sorted(wd.blocked_slots("B", 10)), [1, 2, 3])

    def test_cross_window_negative(self):
        # two windows for B (A at 1 and at 61); Z's forbid couples them:
        # `when B then not B within 60` -> the two B's must be > 1 slot apart
        w1 = sh.Window("R1", "A", 1, 60, ["B"], [], {"B": []})
        w2 = sh.Window("R1", "A", 61, 60, ["B"], [], {"B": []})
        negs = [("B", "B", 60, "R2")]
        # at 60 s: slots {1,2} and {2,3}; B1=1, B2=3 -> 3 > 1+1 ok
        self.assertTrue(sh.jointly_satisfiable([w1, w2], negs, 60))
        # with a 120 s forbid: B2 must be > B1 + 2; slots 1 and 3 fail
        self.assertFalse(sh.jointly_satisfiable([w1, w2], [("B", "B", 120, "R2")], 60))

    def test_cycle_is_unsatisfiable(self):
        wd = sh.Window("R", "A", 1, 60, ["B", "C"], [("B", "C"), ("C", "B")], {"B": [], "C": []})
        self.assertFalse(sh.jointly_satisfiable([wd], [], 1))

    def test_condition_evaluator(self):
        import sleecRealizibilityCheck as r
        r._reset_sleecnorm_state()
        from SleecNorm import parse_sleec_norm
        _m, nrs, *_ = parse_sleec_norm(_read("experiments/annotated/Rumba.sleec"), read_file=False)
        conds = {str(c.condition): c.condition for nr in nrs for c in nr.oc.obligations}
        gf = conds["garbageFull"]
        self.assertTrue(sh._eval_cond(gf, {"garbageFull": True}))
        self.assertFalse(sh._eval_cond(gf, {"garbageFull": False}))
        self.assertIsNone(sh._eval_cond(gf, {}))
        ngf = conds["(not garbageFull)"]
        self.assertTrue(sh._eval_cond(ngf, {"garbageFull": False}))


# ---------------------------------------------------------------------------
# 2. the lemma against the checker
# ---------------------------------------------------------------------------

class TestLemma(unittest.TestCase):
    """model says unsatisfiable at h  =>  tight at h unrealizable on stretch."""

    def _check(self, name, N):
        text, g, tau, vt = _undecided_setup(name, N)
        self.assertEqual(vt.status, "unrealizable")
        windows, negs = sh.diagnose(text, tau, g, None)
        self.assertFalse(sh.jointly_satisfiable(windows, negs, g), "model must see the shortage at g")
        for h in sorted({d for d in range(1, g + 1) if g % d == 0}, reverse=True):
            pred = sh.jointly_satisfiable(windows, negs, h)
            v = tu._run_checker(tu.rewrite(text, h, "tight"), tu.stretch_trace(tau, g // h),
                                N * (g // h), mode="strong", record_proof=False, verbose=False)
            if not pred:
                self.assertEqual(v.status, "unrealizable", (name, N, h))
        return windows, negs

    def test_chain_at_three_horizons(self):
        for N in (1, 2, 3):
            self._check("experiments/chain.sleec", N)

    def test_boundary_conflict(self):
        windows, negs = self._check("experiments/same_window_conflict.sleec", 1)
        for h in (60, 30, 2, 1):
            self.assertFalse(sh.jointly_satisfiable(windows, negs, h))

    def test_strict_and_demo(self):
        self._check("experiments/strict.sleec", 2)
        self._check("demo.sleec", 3)


# ---------------------------------------------------------------------------
# 3. the suggestion and the descent
# ---------------------------------------------------------------------------

class TestSuggestion(unittest.TestCase):

    def test_chain_suggests_30_at_horizon_1(self):
        text, g, tau, vt = _undecided_setup("experiments/chain.sleec", 1)
        hint = sh.suggest_unit(text, tau, g, g, set(vt.culprit_rules))
        self.assertEqual(hint.g_next, 30)
        self.assertIn("D < C < B", hint.reason)

    def test_boundary_conflict_suggests_1(self):
        text, g, tau, vt = _undecided_setup("experiments/same_window_conflict.sleec", 1)
        hint = sh.suggest_unit(text, tau, g, g, set(vt.culprit_rules))
        self.assertEqual(hint.g_next, 1)
        self.assertIn("blocked by A (R2)", hint.reason)

    def test_demo_suggests_1_with_forced_system_trigger(self):
        # R1's trigger callEmergencyServices is a system event forced by R3
        text, g, tau, vt = _undecided_setup("demo.sleec", 3)
        hint = sh.suggest_unit(text, tau, g, g, set(vt.culprit_rules))
        self.assertEqual(hint.g_next, 1)
        self.assertIn("callEmergencyServices", hint.reason)

    def test_descent_jumps_and_agrees_with_walk(self):
        for name, N, expected_units, expected_status in [
            ("experiments/chain.sleec", 1, [60, 30], "realizable"),
            ("experiments/chain.sleec", 2, [60, 15], "realizable"),
            ("experiments/same_window_conflict.sleec", 1, [60, 1], "unrealizable"),
            ("test.sleec", 1, [600, 1], "unrealizable"),
            ("demo.sleec", 3, [5, 1], "unrealizable"),
        ]:
            with self.subTest(name=name, N=N):
                text = _read(name)
                jumped = tu.bounded_unit_check(text, N, jump=True)
                walked = tu.bounded_unit_check(text, N, jump=False)
                self.assertEqual(jumped.units_tried, expected_units)
                self.assertEqual(jumped.status, expected_status)
                self.assertEqual(jumped.status, walked.status)
                self.assertLessEqual(len(jumped.units_tried), len(walked.units_tried))

    def test_jump_never_skips_the_coarsest_realizable_unit(self):
        # chain N=1: walk decides at 30; jump must not land below 30
        text = _read("experiments/chain.sleec")
        jumped = tu.bounded_unit_check(text, 1, jump=True)
        walked = tu.bounded_unit_check(text, 1, jump=False)
        self.assertEqual(jumped.g, walked.g)


if __name__ == "__main__":
    unittest.main()
