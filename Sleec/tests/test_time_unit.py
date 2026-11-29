"""Tests for the time-unit abstraction (sleec_time_unit.py) and its CLI
integration (--normalize-time).

Three layers:
  1. unit computation and the two rewrites (pure text in/out),
  2. the theorem's two sound directions against the ORIGINAL spec on the
     stretched trace (ground truth), on the small specs in experiments/,
  3. CLI smoke: exit codes and the key output lines.
"""

import os
import re
import subprocess
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SLEEC = os.path.dirname(HERE)
ANALYZER = os.path.join(os.path.dirname(SLEEC), "Analyzer")
for p in (SLEEC, ANALYZER):
    if p not in sys.path:
        sys.path.insert(0, p)

import sleec_time_unit as tu  # noqa: E402

EXP = os.path.join(SLEEC, "experiments")
CLI = os.path.join(SLEEC, "sleecRealizibilityCheck.py")


def _read(name):
    path = name if os.path.isabs(name) else os.path.join(SLEEC, name)
    with open(path) as f:
        return f.read()


def _rules(text):
    m = re.search(r"rule_start(.*?)rule_end", text, re.S)
    return [ln.strip() for ln in m.group(1).splitlines() if ln.strip()]


def _cli(*args, timeout=600):
    r = subprocess.run([sys.executable, CLI, *args, "--quiet"],
                       capture_output=True, text=True, timeout=timeout, cwd=SLEEC)
    return r.returncode, r.stdout, r.stderr


# ---------------------------------------------------------------------------
# 1. unit + rewrites
# ---------------------------------------------------------------------------

class TestUnit(unittest.TestCase):

    def test_gcd_over_bounds_and_durations(self):
        cases = {
            "demo.sleec": 5,
            "experiments/chain.sleec": 60,
            "experiments/wide_conflict.sleec": 60,        # 60, 120, 180
            "experiments/aspen_R12_c3.sleec": 60,         # 60, 300
            "experiments/annotated/Rumba.sleec": 60,      # 60, 120, 1200
            "test.sleec": 600,
        }
        for name, g in cases.items():
            with self.subTest(name):
                info = tu.compute_time_unit(_read(name))
                self.assertEqual(info.g, g)
                self.assertEqual(info.blockers, [])

    def test_component_restriction(self):
        text = _read("experiments/annotated/Rumba.sleec")
        self.assertEqual(tu.compute_time_unit(text, {"R2"}).g, 1200)
        self.assertEqual(tu.compute_time_unit(text, {"R6"}).g, 1)   # no deadline

    def test_divisors_descending(self):
        self.assertEqual(tu.UnitInfo(60, "").divisors_desc(),
                         [60, 30, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1])

    def test_timed_negative_with_otherwise_blocks_scaling(self):
        spec = """def_start
    event A
    event B
    event C
def_end
rule_start
    R1 when A then not B within 60 seconds otherwise C within 60 seconds
rule_end
"""
        info = tu.compute_time_unit(spec)
        self.assertEqual(info.g, 1)
        self.assertTrue(info.blockers)
        self.assertEqual(tu.rewrite(spec, 1, "loose"), spec)

    def test_non_dividing_unit_is_rejected(self):
        with self.assertRaises(ValueError):
            tu.rewrite(_read("experiments/chain.sleec"), 7, "tight")


class TestRewrite(unittest.TestCase):

    def test_tight_divides_every_window(self):
        t = tu.rewrite(_read("experiments/chain.sleec"), 60, "tight")
        self.assertEqual(_rules(t), [
            "R1 when A then B within 1 seconds",
            "R2 when A then C within 1 seconds",
            "R3 when A then D within 1 seconds",
            "R4 when B then not C within 1 seconds",
            "R5 when C then not D within 1 seconds",
        ])

    def test_loose_drops_vanished_negative_windows(self):
        t = tu.rewrite(_read("experiments/chain.sleec"), 60, "loose")
        self.assertEqual(_rules(t), [
            "R1 when A then B within 1 seconds",
            "R2 when A then C within 1 seconds",
            "R3 when A then D within 1 seconds",
        ])

    def test_loose_shrinks_surviving_negative_window(self):
        t = tu.rewrite(_read("experiments/wide_conflict.sleec"), 60, "loose")
        self.assertIn("R2 when A then not B within [1 seconds, 2 seconds]", _rules(t))
        self.assertIn("R1 when A then B within [1 seconds, 2 seconds]", _rules(t))

    def test_loose_at_finer_unit_keeps_negatives(self):
        t = tu.rewrite(_read("experiments/chain.sleec"), 30, "loose")
        self.assertIn("R4 when B then not C within [1 seconds, 1 seconds]", _rules(t))

    def test_zero_deadline_untouched_in_tight_dropped_in_loose(self):
        t = tu.rewrite(_read("experiments/strict.sleec"), 60, "tight")
        self.assertIn("R4 when A then not B within 0 seconds", _rules(t))
        l = tu.rewrite(_read("experiments/strict.sleec"), 60, "loose")
        self.assertEqual([r.split()[0] for r in _rules(l)], ["R1", "R3"])

    def test_loose_defeater_negative_becomes_bare_unless(self):
        spec = """def_start
    event A
    event B
    event C
    measure m: boolean
def_end
rule_start
    R1 when A then B within 60 seconds unless {m} then not C within 60 seconds
rule_end
"""
        l = tu.rewrite(spec, 60, "loose")
        self.assertEqual(_rules(l), ["R1 when A then B within 1 seconds unless {m}"])
        t = tu.rewrite(spec, 60, "tight")
        self.assertEqual(_rules(t), [
            "R1 when A then B within 1 seconds unless {m} then not C within 1 seconds"])

    def test_unit_one_is_identity(self):
        s = _read("demo.sleec")
        self.assertEqual(tu.rewrite(s, 1, "tight"), s)
        self.assertEqual(tu.rewrite(s, 1, "loose"), s)

    def test_rewritten_specs_parse(self):
        for name in ("demo.sleec", "experiments/chain.sleec",
                     "experiments/annotated/Rumba.sleec", "test.sleec"):
            text = _read(name)
            g = tu.compute_time_unit(text).g
            for mode in ("tight", "loose"):
                with self.subTest(name=name, mode=mode):
                    tu._parse(tu.rewrite(text, g, mode))   # raises on a bad rewrite


class TestStretch(unittest.TestCase):

    def test_stretch_places_events_at_unit_starts_and_holds_measures(self):
        trace = {"N": 2, "per_step": [
            {"t": 1, "events": {"A"}, "measures": {"m": True}},
            {"t": 2, "events": set(), "measures": {"m": False}},
        ]}
        s = tu.stretch_trace(trace, 3)
        self.assertEqual(s["N"], 6)
        self.assertEqual([st["t"] for st in s["per_step"]], [1, 2, 3, 4, 5, 6])
        self.assertEqual([sorted(st["events"]) for st in s["per_step"]],
                         [["A"], [], [], [], [], []])
        self.assertEqual([st["measures"]["m"] for st in s["per_step"]],
                         [True, True, True, False, False, False])


# ---------------------------------------------------------------------------
# 2. theorem directions, ground truth = original spec on stretch(tau)
# ---------------------------------------------------------------------------

class TestSoundDirections(unittest.TestCase):
    """loose UNSAT => original UNSAT ;  tight SAT => original SAT."""

    def _directions(self, name, N, g):
        text = _read(name)
        tight = tu.rewrite(text, g, "tight")
        tau = tu._sampler(tight, N, legacy=False, verbose=False).next_trace()
        self.assertIsNotNone(tau)
        oc = tu.check_trace_at_unit(text, tau, N, g)
        orig = tu._run_checker(text, tu.stretch_trace(tau, g), N * g,
                               mode="strong", record_proof=False, verbose=False)
        if oc.loose == "unrealizable":
            self.assertNotEqual(orig.status, "realizable", (name, N, g))
        if oc.tight == "realizable":
            self.assertNotEqual(orig.status, "unrealizable", (name, N, g))
        return oc, orig.status

    def test_chain_is_undecided_at_60_and_realizable_at_30(self):
        oc, orig = self._directions("experiments/chain.sleec", 1, 60)
        self.assertEqual(oc.status, "undecided")
        self.assertEqual(orig, "realizable")
        oc, _ = self._directions("experiments/chain.sleec", 1, 30)
        self.assertEqual(oc.status, "realizable")

    def test_wide_conflict_unrealizable_at_coarse_unit(self):
        oc, orig = self._directions("experiments/wide_conflict.sleec", 1, 60)
        self.assertEqual(oc.status, "unrealizable")
        self.assertEqual(orig, "unrealizable")

    def test_demo_needs_unit_one(self):
        oc, _ = self._directions("demo.sleec", 3, 5)
        self.assertEqual(oc.status, "undecided")   # the 5 s forbid window vanished
        oc, orig = self._directions("demo.sleec", 3, 1)
        self.assertEqual(oc.status, "unrealizable")
        self.assertEqual(orig, "unrealizable")

    def test_boundary_conflict_needs_tight(self):
        # loose alone misses a conflict sitting exactly on a window boundary
        for g in (60, 30):
            oc, orig = self._directions("experiments/same_window_conflict.sleec", 1, g)
            self.assertEqual(oc.loose, "realizable")
            self.assertEqual(oc.tight, "unrealizable")
            self.assertEqual(oc.status, "undecided")
            self.assertEqual(orig, "unrealizable")
        oc, _ = self._directions("experiments/same_window_conflict.sleec", 1, 1)
        self.assertEqual(oc.status, "unrealizable")

    def test_strict_directions_hold(self):
        for g in (60, 20, 1):
            self._directions("experiments/strict.sleec", 2, g)


class TestBoundedUnitCheck(unittest.TestCase):

    def test_descends_until_decided(self):
        res = tu.bounded_unit_check(_read("experiments/chain.sleec"), 1)
        self.assertEqual(res.status, "realizable")
        self.assertEqual(res.units_tried, [60, 30])
        self.assertEqual(res.g, 30)
        self.assertIn("aligned", res.qualifier)

    def test_unreal_stops_at_first_unit(self):
        res = tu.bounded_unit_check(_read("experiments/wide_conflict.sleec"), 1)
        self.assertEqual(res.status, "unrealizable")
        self.assertEqual(res.units_tried, [60])
        self.assertEqual(res.qualifier, "")

    def test_pinned_unit_one_is_plain_check(self):
        res = tu.bounded_unit_check(_read("demo.sleec"), 3, units=[1])
        self.assertEqual(res.status, "unrealizable")
        self.assertEqual(res.units_tried, [1])

    def test_b_max_scales(self):
        text = _read("experiments/aspen_R12_c3.sleec")
        self.assertEqual(tu.b_max_at_unit(text, 60)["b_max"], 7 ** 4)
        self.assertEqual(tu.b_max_at_unit(text, 1)["b_max"], 302 ** 4)


# ---------------------------------------------------------------------------
# 3. CLI
# ---------------------------------------------------------------------------

class TestCLI(unittest.TestCase):

    def test_unreal_certificate_exit_1(self):
        rc, out, _ = _cli(os.path.join(EXP, "wide_conflict.sleec"),
                          "--sample", "1", "--realizability-check", "--normalize-time")
        self.assertEqual(rc, 1)
        self.assertIn("time unit g = 60 s", out)
        self.assertIn("certificate at unit 60 s", out)

    def test_real_qualified_exit_0(self):
        rc, out, _ = _cli(os.path.join(EXP, "chain.sleec"),
                          "--sample", "1", "--realizability-check", "--normalize-time")
        self.assertEqual(rc, 0)
        self.assertIn("UNDECIDED at unit 60s", out)
        self.assertIn("units tried: 60s, 30s", out)
        self.assertIn("aligned to the time unit 30 s", out)

    def test_loose_sat_never_prints_plain_realizable(self):
        rc, out, _ = _cli(os.path.join(SLEEC, "demo.sleec"),
                          "--sample", "3", "--realizability-check", "--normalize-time")
        self.assertEqual(rc, 1)
        self.assertNotIn("REALIZABLE at unit 5s", out)
        self.assertIn("UNDECIDED at unit 5s", out)

    def test_decompose_per_component_units(self):
        rc, out, _ = _cli(os.path.join(EXP, "annotated", "Rumba.sleec"),
                          "--sample", "1", "--realizability-check",
                          "--normalize-time", "--decompose")
        self.assertEqual(rc, 0)
        self.assertIn("5 component(s); each gets its own unit", out)
        self.assertIn("[component 1/5] time unit g = 60 s", out)
        self.assertIn("[component 3/5] time unit g = 1 s", out)

    def test_max_bound_at_unit(self):
        rc, out, _ = _cli(os.path.join(EXP, "aspen_R12_c3.sleec"),
                          "--max-bound", "--normalize-time")
        self.assertEqual(rc, 0)
        self.assertIn("B_max(g) = 2,401 units = 144,060 s", out)

    def test_auto_bound_certifies_at_unit(self):
        rc, out, _ = _cli(os.path.join(EXP, "aspen_R12_c3.sleec"),
                          "--auto-bound", "--normalize-time")
        self.assertEqual(rc, 0)
        self.assertIn("REAL at N=2,401 units of 60 s", out)
        self.assertIn("aligned to 60-second units", out)

    def test_bad_pinned_unit_exit_2(self):
        rc, _, err = _cli(os.path.join(EXP, "chain.sleec"),
                          "--sample", "1", "--realizability-check", "--normalize-time", "7")
        self.assertEqual(rc, 2)
        self.assertIn("does not divide", err)

    def test_without_flag_behaviour_unchanged(self):
        rc, out, _ = _cli(os.path.join(SLEEC, "demo.sleec"),
                          "--sample", "3", "--realizability-check")
        self.assertEqual(rc, 1)
        self.assertNotIn("normalize-time", out)


if __name__ == "__main__":
    unittest.main()
