# SLEEC Bounded Realizability

CLI and library for summarizing a SLEEC spec, sampling partial environment
traces that maximally trigger rules, and checking whether those partial
traces admit a bounded extension under the SLEEC rules.

Built directly on top of the existing LEGOS research code — `sleecParser`,
`SleecNorm`, and `Analyzer` — with no invented SLEEC semantics. The
realizability check reuses `WhenRule.get_rule()` (the same FOL\* encoding
`check_conflict` uses) for **strong** mode, and `SleecNorm.encode_limited`
(the same encoding `check_situational_conflict` uses) for **weak** mode.

---

## Quick reference

```
python3 sleecRealizibilityCheck.py <file.sleec> [options]
```

| Flag | Effect |
|---|---|
| (no flag) | Print declarations, rule summary, inferred event roles |
| `--normalize` | Also print the `SleecNorm` obligation form per rule |
| `--sample N` | Sample one partial trace of horizon `N` |
| `--sample N --abstract` | Use the abstract sampler (recommended) |
| `--sample N --k K` | Stream up to `K` distinct max-triggering traces (ALO blocking) |
| `--sample N --realizability-check` | Also run the realizability check on each sampled trace |
| `--weak` | Use bounded-weak semantics (default is strong) |
| `--no-rules` / `--no-roles` | Drop the corresponding summary section |
| `--quiet` / `-q` | Suppress solver chatter |

Exit code is `1` when `--realizability-check` found any unrealizable trace,
`0` otherwise — suitable for CI gating.

Example:

```bash
# Strong (default) — matches the paper's LEGOS(R, p_trace, t)
python3 sleecRealizibilityCheck.py demo.sleec --sample 5 --abstract --realizability-check

# Weak — bounded-weak semantics (obligations past horizon are vacuous)
python3 sleecRealizibilityCheck.py demo.sleec --sample 5 --abstract --realizability-check --weak
```

---

## The three analyses

### 1. Summarize

```bash
python3 sleecRealizibilityCheck.py demo.sleec
```

Prints declared events, measures, constants; per-rule one-line summary
(trigger, condition, primary response, time window, defeater count); and
the inferred environment-vs-system event partition.

An event is **system** if it appears anywhere in any rule's response
(primary, otherwise, else, or any defeater consequence). Everything else
is **environment**. Dual-role events (trigger AND response) count as
system per the "in-response wins" rule; they're annotated in a note.

### 2. Sample a partial trace

```bash
python3 sleecRealizibilityCheck.py demo.sleec --sample 5 --abstract
```

Samples a partial trace of horizon `N` over **environment events** and
**measure valuations**. Two samplers:

- **`AbstractTraceSampler`** (`--abstract`, recommended) — per-rule Bool
  assumption `a_{r,t}` per (rule, step), bound to the rule's condition
  via `Iff`. Environment events are implicitly on at every step. MaxSAT
  maximizes satisfied assumptions ⇒ maximum rule triggering.
- **`TraceSampler`** (default) — per-step SSA over both env events and
  measures. More fine-grained but slower.

Both support streaming multiple distinct traces via ALO blocking
(`Or(previously-inactive)` asserted as a hard constraint between calls).

### 3. Check realizability

```bash
python3 sleecRealizibilityCheck.py demo.sleec --sample 5 --abstract --realizability-check
```

For each sampled partial trace, solve a FOL\* query that asks whether the
system can extend the trace with system events so that the SLEEC rules
hold. On unrealizable traces, the tool prints a `!!! UNREALIZABLE PARTIAL
TRACE !!!` banner with the offending trace re-displayed.

---

## The two semantics

The realizability check comes in two modes: **strong** (default) and
**weak** (`--weak`). They differ in which FOL\* encoding of the rules
gets asserted.

### Strong (default) — `WhenRule.get_rule()`

Uses the canonical encoding from `sleecOp.py`, the same one `check_conflict`
uses for the classic conflict-detection analysis:

```
# For each rule `when <trigger> [and <cond>] then <Δ-window response>`:
∀ t ∈ TriggerClass.  ∃ m ∈ Measure. (t.time = m.time)
    ∧ (if a condition: OR(¬condition(t,m), response(t,m))
       else:             response(t,m))
# response(t,m) is:
∃ r ∈ ResponseClass.  t.time + start  ≤  r.time  ≤  t.time + end
```

Every trigger is required to have a response *actually placed in its
window*. **No horizon guard.** System events can occur beyond N if needed —
the window is what matters, not N.

### Weak (`--weak`) — `NormalizedRule.encode_limited`

Uses the encoding from `SleecNorm.py`, the same one
`check_situational_conflict` uses:

```
∀ t ∈ TriggerClass.  t.time ≤ c_measure.time  ⟹
   ∃ m ∈ Measure. (m.time = t.time)  ∧  obligation_chain.encode_limited(m, c_measure)
# For a positive obligation (after NOT(violated) simplification):
   (m.time + end ≤ c_measure.time)  ⟹  ∃ r in window
```

The obligation is enforced **only when the deadline is within the horizon**
(`c_measure.time = N`). Deadlines beyond `N` are treated as "not yet
demonstrably violated" and so vacuously satisfied.

### Side-by-side comparison

| Property | Strong | Weak |
|---|---|---|
| Source encoding | `WhenRule.get_rule()` (`sleecOp.py`) | `NormalizedRule.encode_limited` (`SleecNorm.py`) |
| Used elsewhere for | `check_conflict`, `check_redundancy` | `check_situational_conflict` |
| Horizon clause | None. Response must be in window. | `deadline ≤ horizon` gates the window check. |
| Effect of horizon `N` | Only bounds the trace, not the rules. | Controls which obligations are enforced. |
| System extension | Unbounded — system events may occur past N. | Effectively unbounded, but obligations past N are vacuous. |
| Catches the `demo.sleec` cascade? | Yes, from N=3. | Only once N ≥ 10. |
| False positives | No (if SAT, a real extension exists). | No. |
| False negatives (missed UNREAL) | Only when the seed doesn't trigger the conflicting rules. | Can fail to catch obligations whose deadlines exceed `N`. |

---

## Strong ⟹ weak (theorem + empirical check)

**Claim**: If a partial trace is **strong-realizable**, it is also
**weak-realizable**. Contrapositive: if **weak-unrealizable**, then also
**strong-unrealizable**.

**Proof sketch**. Let `p_trace` be the partial trace, `F_strong` and
`F_weak` the FOL\* queries. Then for every positive obligation with trigger
`t` and window `[t.time + start, t.time + end]`:

```
F_strong demands:   ∃ r ∈ Resp. r.time ∈ [t.time + start, t.time + end]
F_weak   demands:   (t.time + end > N) ∨ (∃ r ∈ Resp. r.time ∈ [t.time + start, t.time + end])
```

The weak constraint is the strong constraint disjoined with a free pass,
so `F_strong ⟹ F_weak` pointwise. Since both queries are conjunctions of
per-rule constraints, a model of `F_strong` is also a model of `F_weak`.
Hence strong-SAT ⟹ weak-SAT. By contraposition, weak-UNSAT ⟹ strong-UNSAT.

**Empirical check** on demo.sleec:

| N | strong | weak | strong ⟹ weak holds? |
|---|---|---|---|
| 3 | UNREAL | REAL | ✓ (no constraint on UNR rows) |
| 5 | UNREAL | REAL | ✓ |
| 10 | UNREAL | UNREAL | ✓ |
| 15 | UNREAL | UNREAL | ✓ |

No case shows strong=REAL with weak=UNREAL. Consistent with the proof.

Operational consequence:

- **Strong is more sensitive.** It catches cascading conflicts at smaller
  N. Use strong for catching spec bugs.
- **Weak is more tolerant.** It gives the system credit for "we'll figure
  it out past the horizon". Use weak when you want situational-conflict
  semantics (matches `check_situational_conflict`).

---

## End-to-end pipeline

```
                    +------------------+
                    |  .sleec source   |
                    +------------------+
                             |
                             v
                    +------------------+      (sleecParser)
                    |    textX AST     |
                    +------------------+
                       |             |
         classify_events|             |parse_sleec_norm (SleecNorm)
                       v             v
               +------------+  +-----------------------+
               |  env / sys |  |   NormalizedRule[]    |
               |  partition |  |  + WhenRule[] (og)    |
               +------------+  +-----------------------+
                     |                    |
                     |                    |
                     v                    v
         +--------------------+   +------------------------------+
         | AbstractTraceSampler|  | RealizabilityChecker         |
         |   z3.Optimize        |  |                              |
         |   MaxSAT             |  |   mode="strong":             |
         |   soft: a_{r,t}      |  |     AND(wr.get_rule() for wr |
         |   ALO blocking       |  |         in og_rules)         |
         +---------------------+   |   mode="weak":               |
                     |             |     AND(nr.encode_limited    |
                     v             |         for nr in rules)     |
               partial trace       |   + trace_assertions         |
          (env events + measures)  |   + check_property_refining  |
                                   +------------------------------+
                                                |
                                                v
                                  realizable / unrealizable
                                  (+ instantiated extension)
```

---

## Frontend

```bash
cd Sleec
python3 sleecFrontEnd.py
```

Click **"check realizability (bounded strong)"**. A dialog prompts for
`N`. The output pane shows the sampled partial trace, then the verdict.
On unrealizable, the banner is shown with the offending trace.

The frontend uses strong semantics. If you want weak, use the CLI with
`--weak`.

---

## Library API

```python
import sys
sys.path.insert(0, "../Analyzer")
sys.path.insert(0, ".")

from sleecParser import parse_sleec, read_model_file
import sleecRealizibilityCheck as srlc

model_str = read_model_file("demo.sleec")
model, *_ = parse_sleec("demo.sleec", read_file=True)

# 1. Sample.
sampler = srlc.AbstractTraceSampler(model, N=5, verbose=False)
trace = sampler.next_trace()

# 2. Check (strong by default).
checker = srlc.RealizabilityChecker(model, N=5, model_str=model_str)
verdict = checker.check(trace, verbose=False)
print(verdict.status)                # "realizable" or "unrealizable"

# Explicit weak mode:
weak_checker = srlc.RealizabilityChecker(model, N=5, model_str=model_str, mode="weak")
```

---

## Time unit (`--normalize-time`)

Deadlines in minutes or hours make the second-resolution horizon and the
completeness threshold `B_max = (T_max + 2)^|R| · |H|` enormous. The time
unit abstraction runs the check at a coarser clock and transfers verdicts
back soundly.

### What is not sound

Dividing every constant by their gcd g (what `tools/normalize_time.py`
emits) does **not** preserve verdicts. Time in FOL\* is an integer, and a
negative obligation `when T then not X within e` is

```
∀x:X. x.time ≤ T.time − 1  ∨  x.time ≥ T.time + e + 1
```

The `±1` are not multiples of g: a 60 s window holds up to 61 strictly
ordered events, a 1-step window holds 2. `experiments/chain.sleec`
(`A→B, A→C, A→D within 60`, `B→not C within 60`, `C→not D within 60`) is
REALIZABLE at 60 s (D@1, C@2, B@3) and UNREALIZABLE after `/60`.

### The two rewrites

Let g divide every window bound `s, e` and every `for` duration.

| rewrite | positive windows | negative windows `[s, e]` | strict relations |
|---|---|---|---|
| tight | `[s/g, e/g]` | `[s/g, e/g]` | kept, scaled |
| loose | `[s/g, e/g]` | `[s/g + 1, e/g − 1]`, dropped if empty | `happenBefore`, `mutualExclusive`, `until` dropped |

For a unit-g environment trace τ, `stretch(τ)` is the second-resolution
trace with env events at multiples of g and measures held inside each unit.

**Theorem.** (a) If `stretch(τ) ∪ S ⊨ R` then `τ ∪ ⌊S/g⌋ ⊨ R_loose`.
(b) If `τ ∪ S′ ⊨ R_tight` then `stretch(τ) ∪ g·S′ ⊨ R`.

*Proof.* Write φ(x) = ⌊x/g⌋; for g | c, ⌊(x+c)/g⌋ = φ(x) + c/g, and φ is
monotone. (a) Conditions agree because the measure at t is the held value
of its unit. A positive witness `t+s ≤ x ≤ t+e` gives
`φ(t) + s/g ≤ φ(x) ≤ φ(t) + e/g`. A negative leaf gives every X either
`x ≤ t+s−1`, so `φ(x) ≤ φ(t) + s/g`, below the shrunk window, or
`x ≥ t+e+1`, so `φ(x) ≥ φ(t) + e/g`, above it. (b) All times are
multiples of g; multiply the scaled inequalities by g. ∎

Hence, per trace at unit g:

| loose | tight | verdict |
|---|---|---|
| UNSAT | — | **UNREALIZABLE**, a certificate for the original spec at N·g seconds |
| SAT | SAT | **REALIZABLE against environments aligned to g-second units** |
| SAT | UNSAT | undecided at g; retry with the next divisor of g (at g = 1 both are the original) |

The REALIZABLE qualifier is real: whether a g-aligned adversary is as
strong as a full-resolution one is not proved. UNREALIZABLE has no
qualifier.

### Bound

The lookahead-state argument is step-agnostic, so on the tight rewrite

```
B_max(g) = (T_max/g + 2)^|R| · 2^(c_hb + c_un) · ∏_j (N_j/g + 1)    [units]
```

`experiments/aspen_R12_c3.sleec`: 302⁴ ≈ 8.3·10⁹ at 1 s, 7⁴ = 2,401 units
at 60 s, certified by `--auto-bound --normalize-time` in under a second.

### Usage

```bash
# bounded check at N units; unit auto (gcd) or pinned to G seconds
python3 sleecRealizibilityCheck.py SPEC --sample N --realizability-check --normalize-time [G]
# per-component units
python3 sleecRealizibilityCheck.py SPEC --sample N --realizability-check --normalize-time --decompose
# escalation: loose at every horizon, tight only at B_max(g)
python3 sleecRealizibilityCheck.py SPEC --auto-bound --normalize-time [--decompose]
# B_max at the unit
python3 sleecRealizibilityCheck.py SPEC --max-bound --normalize-time [--decompose]
# the rewrites themselves, and an experiment comparing with the original at N·g
python3 tools/time_unit.py SPEC --rewrite tight|loose
python3 tools/time_unit.py SPEC --experiment --bounds 1 2 3
```

Engine: `sleec_time_unit.py` (`compute_time_unit`, `rewrite`,
`check_trace_at_unit`, `bounded_unit_check`, `escalation_search`).

### Choosing the next unit after an undecided result

An undecided result (loose realizable, tight unrealizable) means some
positive obligation has no admissible slot left in its window at this unit.
`sleec_slot_hint.py` reads which one off the tight check's UNSAT core and the
sampled trace, and names the coarsest smaller divisor at which every window
can be satisfied, instead of stepping through the divisors one by one.

The model, per sampled trace at unit g: environment events occur at the
first second of their step; a system event is forced at that second when an
obligation with no deadline fires there (one level). A culprit positive
obligation `when T then X within w` firing at second s0 opens the window
`[s0, s0+w]` for X. A forced `Z` with `when Z then not X within d` blocks X
at the slots meeting `[z, z+d]`; a forced `Y` with `when X then not Y within
d` blocks X at the slots meeting `[m-d, m]`; and for two heads `Z`, `Y` of
any windows with `when Z then not Y within d`, `Y` may not sit in
`[sz, sz + d/h]`. The windows are *jointly satisfiable at h* when z3 finds a
slot per (window, head) meeting all of this.

**Lemma.** If the windows are not jointly satisfiable at h, the tight rewrite
at unit h is unrealizable on the stretched trace. (Any tight schedule yields
such an assignment: pick one occurrence per window and head; the forbids
translate exactly to the blocked slots and the separation constraints.) So
the units the hint skips could not have certified REALIZABLE. A skipped unit
might have given a loose UNREALIZABLE earlier; that is delayed to a finer
unit, never lost. Soundness of every reported verdict is independent of the
units tried.

The prediction uses the windows of all rules (the core was minimised at g;
another rule may bite at a finer unit); the explanation names the culprit
window. The horizon `N` is a number of steps at every unit, so a retry at a
finer unit covers `N·h` seconds; the summary line prints the span. In
`--auto-bound` the horizons are recomputed from `T_max/g` at each unit. Validation: `tools/validate_slot_hint.py SPEC... --bounds 1 2 3`
checks the lemma against the checker at every divisor and reports whether
the hint was exact. On chain (N=1,2,3), strict, same_window_conflict, demo,
Rumba and ALMI, 2026-11-26: no violation; the hint was exact or one divisor
too coarse (then the next round re-diagnoses). In the CLI the hint is printed
as `slot diagnosis: ...; next unit X s`. Measured on the three undecided case
studies at horizon 2: safescade 15.6 s (24 units) → 2.1 s (2 units); ALMI
and Rumba unchanged at two units each.

Limits:
- A timed negative primary with `otherwise` anchors its alternative on the
  first violation; its polarity is not read off the `not` keyword, so such
  specs are not scaled (g = 1, reason printed).
- Loose drops a whole rule when its primary negative window vanishes, and
  drops `happenBefore` rather than relaxing `<` to `≤` (SLEEC has no `≤`
  relation). Both are sound and lose precision only.
- Component spec texts carry the whole source rule of each normalized
  branch, so components may share rules; each component is still a
  sub-spec and the per-component verdicts remain sound.
- Beyond the horizon the FOL\* query lets the solver choose measures; the
  proof assumes held measures there. A loose UNSAT is still a genuine
  UNREALIZABLE (no extension exists even with helpful held measures).
- The FOL\* volume budget (200 objects) bounds the horizon the checker can
  decide; raising it makes long traces very slow.

---

## SleecNorm bug fixes applied

Two bugs discovered and fixed during this work. Both affected
`encode_limited` (weak) and therefore also any analysis using it:

1. **Chained comparison dropping the lower window bound** —
   `TimeWindow.encode` had `a <= b <= c` which, under pysmt's overloaded
   `<=`, returned only `(b <= c)` because the FNode returned by the first
   comparison is truthy and `and` short-circuits to return the second.
   Fixed by `AND(a <= b, b <= c)`.
2. **Free `t_measure` existential** — `NormalizedRule.encode_limited`'s
   `exist(Measure, λ t_measure: ...)` wasn't pinned to `trigger.time`, so
   the solver could pick any measure anchor to vacuously satisfy the
   obligation. Fixed with an explicit `EQ(t_measure.time, trigger.time)`
   inside the existential.

`check_situational_conflict` still correctly identifies situational
conflicts on `demo.sleec` and `test.sleec` after these fixes.

---

## Running the test suite

```bash
cd Sleec
python3 -m unittest test_sleecRealizibilityCheck.py
```

41 tests. One regression lock ensures demo.sleec@N=5 returns UNREALIZABLE
under strong semantics (`test_demo_sleec_strong_is_unrealizable`).
