# Time-unit abstraction: the problem and how the literature solves it

Companion to `README_realizability.md`, section "Time unit", and to
`sleec_time_unit.py`. Claims about papers are paraphrased from the cited
sources; wording was rephrased for compliance with licensing restrictions.

## 1. The problem

SLEEC deadlines are written in minutes and hours. The realizability
checker works in integer seconds. Both the completeness threshold
`B_max = (T_max + 2)^|R| · |H|` and the FOL* query size grow with the
number of steps, so a four-rule spec with a five-minute deadline has
`B_max ≈ 8·10^9` and cannot be certified.

The obvious fix, dividing every constant by their gcd g and checking the
scaled spec, is not verdict-preserving. In integer time a negative
obligation `not X within [s, e]` means `x ≤ t+s−1 ∨ x ≥ t+e+1`, and the
`±1` are not multiples of g. Concretely, a window of w seconds holds
w + 1 strictly ordered events; the scaled window holds w/g + 1. Two
specs in `experiments/` show the two failure directions:

| spec | original | scaled by gcd | failure |
|---|---|---|---|
| `chain.sleec` (D < C < B forced inside a 60 s window) | realizable | unrealizable | false conflict: too few slots |
| `same_window_conflict.sleec` (`B within 60`, `not B within 60`) | unrealizable | realizable if the forbid is weakened | missed conflict on the boundary |

## 2. What we implemented

Two rewrites of the spec at unit g (all constants divided by g):

- **tight**: windows `[s/g, e/g]`. Stronger than or equal to the original
  on g-aligned environments. A tight REALIZABLE transfers to the original.
- **loose**: negative windows shrunk by one unit per side,
  `[s/g+1, e/g−1]`, dropped when empty; strict relations dropped. Weaker
  than or equal to the original. A loose UNREALIZABLE transfers.

Per trace: loose unrealizable ⇒ UNREALIZABLE; else tight realizable ⇒
REALIZABLE (for environments aligned to g-second units); else undecided,
refine g to its next divisor. Proof in `README_realizability.md`. Bound
at the unit: `B_max(g) = (T_max/g + 2)^|R| · |H(g)|`.

## 3. The same problem in the literature

### 3.1 Digitization (Henzinger, Manna, Pnueli, 1992)

["What good are digital clocks?"](https://link.springer.com/chapter/10.1007/3-540-55719-9_103)
asks when checking a real-time property at integer observation points is
enough for behaviours at arbitrary real times. The answer depends on the
shape of the timing constraints: closed constraints (`≤ c`, `≥ c`) are
preserved when a fine behaviour is rounded onto the coarse grid ("closed
under digitization"); open constraints (`< c`, `> c`) are preserved only
in the opposite direction ("closed under inverse digitization"). A
property with both kinds is handled by a conservative approximation:
bracket it between a digitizable under- and over-approximation and check
each. See also the survey of these results in
[Dasgupta, "A note on digitization of real-time models and logics" (arXiv 1806.08920)](https://arxiv.org/html/1806.08920).

Mapping to SLEEC: a positive obligation `B within [s, e]` is two closed
constraints and survives both directions. A negative obligation is the
complement of a closed interval, i.e. open, and survives one direction.
The `±1` we meet is the integer form of open vs closed. Loose/tight is
HMP's conservative approximation applied to SLEEC rules.

### 3.2 Sampling invariance for MTL (Furia & Rossi, 2006–2010)

["A theory of sampling for continuous-time Metric Temporal Logic"](https://arxiv.org/abs/0911.5642)
(ACM TOCL 2010; earlier FORMATS 2006, FM 2008) refines digitization for
MTL with a sampling period δ. Their *canonical adaptations* change the
interval of each operator when moving between time domains: intervals of
universal ("always") operators are rounded down or shrunk, intervals of
existential ("eventually") operators are rounded up or grown by one
sampling period per side. This is the under/over pair with a precise
syntactic recipe. The results hold for *flat* formulas (no nested
temporal operators) and need *non-Berkeley* behaviours: the behaviour
must not change faster than the sampling period. Their verification
algorithm is explicitly partial: when the two approximations disagree
it returns no answer (their §4.2.2, "Incompleteness").

Mapping to SLEEC: a rule `when T then not X within [s, e]` is a flat
universal operator, and loose's `[s/g+1, e/g−1]` is its canonical
adaptation. SLEEC rules are flat (one trigger, one window), which is
the fragment their theorem covers. Non-Berkeleyness is the analogue of
our "enough slots per window" criterion: both say the behaviour must be
slow relative to the unit. Their incompleteness is our undecided case.

### 3.3 Discretization step from the number of events (Asarin, Maler, Pnueli, 1998)

["On discretization of delays in timed automata and digital circuits"](https://link.springer.com/chapter/10.1007/BFb0055642)
(CONCUR 1998; related earlier work by Göllü, Puri, Varaiya, 1994) asks
whether a system with real-valued delays in integer-bounded closed
intervals can be analysed on a time grid without losing qualitative
behaviours. For acyclic circuits whose inputs change once the answer is
positive: a grid step δ exists that depends on the maximal number of
events that can occur, and restricting events to multiples of δ
preserves all qualitative behaviours. For cyclic systems the answer is
negative in general.

Mapping to SLEEC: this is the slot criterion `g ≤ w/m` (m = longest
chain of events forced into one window). The positive result for
acyclic systems supports the conjecture that at such a g the tight
rewrite is complete; the negative result for cyclic systems is a
warning for cascaded rules (`A → B`, `B → C within …`), which is exactly
the case the completeness proof still lacks.

### 3.4 Sampled semantics of timed automata (Krčál, Pelánek 2005; Abdulla, Krčál, Yi 2007, LMCS 2010)

[Sampled semantics](https://arxiv.org/abs/1007.2783) interprets a timed
automaton with a fixed time step ε. Some dense-time behaviours are
realizable at no sampling rate at all, and deciding whether a property
holds for every rate is as hard as the dense case
([Sampled universality](https://link.springer.com/chapter/10.1007/978-3-540-71389-0_2)).
Mapping: our unit descent 60 → 30 → … → 1 is sampled semantics with
ε = g; the literature confirms that no single ε is guaranteed and
refinement is the method.

### 3.5 Decidability of the completeness question (Ouaknine & Worrell, 2003)

["Revisiting digitization, robustness, and decidability for timed automata"](https://people.mpi-sws.org/~joel/publications/digitrobust03.pdf)
(LICS 2003): whether a timed automaton is closed under digitization is
decidable; whether it is closed under *inverse* digitization is not.
Mapping: "is the coarse analysis complete for this spec" is the hard
direction. The slot criterion should be expected to be a sufficient
condition for the SLEEC fragment, not a decision procedure, and the
runtime pair stays as the guarantee.

### 3.6 Robustness and implementability (Bouyer, Markey, Sankur et al., 2011–2013)

A later line asks the converse question: given a dense-time model, can it
be *made* samplable, i.e. transformed so that some fixed grid preserves
its semantics?
["Timed automata can always be made implementable"](https://people.irisa.fr/Nicolas.Markey/PDF/MyPapers/concur2011-BLMST.pdf)
(CONCUR 2011) answers yes for timed automata by enlarging guards by a
small parameter; the robustness survey by
[Bouyer, Markey, Sankur (RP 2013)](https://lsv.ens-paris-saclay.fr/~bouyer/equalis/files/BMS-rp13.pdf)
collects the related results. Mapping: our loose rewrite is a guard
enlargement of exactly this kind (negative windows relaxed by one
unit). The robustness view suggests a different product: instead of
reporting "undecided", report the smallest perturbation of the
deadlines under which the verdict is stable.

## 4. What later work adds to HMP 1992

| year | work | addition relevant here |
|---|---|---|
| 1992 | HMP digitization | closed vs open constraints; under/over pair |
| 1994–98 | Göllü–Puri–Varaiya; Asarin–Maler–Pnueli | grid step chosen from the number of events; negative result for cyclic systems |
| 2003 | Ouaknine–Worrell | completeness direction undecidable in general |
| 2005–10 | Krčál–Pelánek; Abdulla–Krčál–Yi | sampled semantics; no universal sampling rate |
| 2006–10 | Furia–Rossi | per-operator canonical adaptations; flat fragment; slowness (non-Berkeley) condition; explicit incompleteness |
| 2011–13 | Bouyer–Markey–Sankur et al. | robustness: enlarge guards so that a grid exists; implementability |

No later result removes the need for the pair when both open and closed
constraints are present and time is discrete. What improves is (a) how
the unit is chosen (from the event count rather than the gcd), and (b)
what is reported when the pair disagrees (a robustness margin rather
than "undecided").

## 5. Consequences for this tool

1. The design is the standard one. Loose/tight = HMP's conservative
   approximation = Furia–Rossi's canonical adaptations for flat MTL.
2. Choosing g from the longest forced chain per window (§3.3) is the
   established improvement over the gcd. Implement it as the starting
   unit of the descent; keep the pair.
3. A static "tight alone is complete at this g" claim needs a proof for
   cascaded rules; §3.3's negative result for cyclic systems says it
   will not hold for every spec.
4. The root cause is discrete time. Under dense time (reals or
   rationals, LRA in the solver) scaling by any positive factor is
   exact and the pair is unnecessary, because the region construction
   for timed automata already scales constants freely. The price is a
   semantic change: in dense time any finite ordering chain fits in any
   positive window, so `chain.sleec` is realizable at every unit while
   `same_window_conflict.sleec` stays unrealizable. Whether SLEEC's
   intended time is integer seconds or dense is a question for the
   language authors.
