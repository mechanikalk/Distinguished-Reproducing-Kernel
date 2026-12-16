# Joint reconstruction and proof replay

[The existence theorem](NativeReplaySolution.lean#L35) constructs examples for **all four pairs of signs**. For each pair it gives two complete point operations that work for every choice of original registers and their contents. Each state carries the earlier 30 interpreted claims and 35 new ones. The two lists have separate address spaces and overlap in mathematical content.

[The point theorem](NativeReplayPointCycle.lean#L34) characterizes the observations that admit a unique point history for the given cells. [The archive theorem](NativeReplayBothBooks.lean#L37) gives the corresponding unique history with the prescribed proof generator. In both cases the two entire operations have type `X → X → X`. The signs, ordered frame, relation and history are recovered together. Each state returns in exactly four steps. Later signs remain free. Each ordered frame admits exactly two conjugate imaginary marks.

## A fixed point of propositions

For every natural index n, [the equation](NativeReplayFixed.lean) says that V(n) holds exactly when a rule with head n has all its premises true. The [37 rules](NativeReplayProgram.lean) have no empty premises and no rule uses its own conclusion as a premise. The [constructive proof](NativeReplayPureBoundary.lean#L30) gives the exact shape of every solution.

```text
V(n) ↔ V(14) ∧ n < 35
```

Every supported fact leads to address 14 by following strictly lower ranks. From 14 another induction reaches every valid address. [One true claim](NativeReplayPure.lean#L130) therefore forces the full assignment pointwise, with every other index false. These proofs have **empty Lean axiom lists**. The empty assignment satisfies the equation too. Taking V(n) to mean P and n < 35 gives a solution for any proposition P. In this example inhabitation is equivalent to P. Writing P alone provides no proof of P. A uniform case split into empty or full for arbitrary propositional solutions is equivalent to excluded middle.

[The meanings](NativeReplayMeaning.lean) fix address 14 as existence of a chart with the specified marks. [Rule validity](NativeReplayValidity.lean) is proved on arbitrary points, relations and marks. For this interpretation, [nonempty recoverability](NativeReplayClosure.lean#L45) is equivalent to the simultaneous geometric test. On a relation with no forbidden rectangle, address 0 already holds and the equation alone is equivalent to the marked chart.

| Forward proof | Initial addresses | Steps to recover all 35 |
| --- | --- | ---: |
| Drawings | 0, 1, 2, 3, 4 | 30 |
| Point comparisons | 0, 1, 2, 31, 33 | 30 |
| Marked chart | 14 | 34 |

[Omission proofs](NativeReplayOmissions.lean) show that deleting any one premise from its route prevents every forward proof of the chart from the remaining list. This is minimality inside the given implication calculus. Stronger geometric arguments could justify more rules.

## What is recovered jointly

The [first test](NativeReplayGround.lean) weakens the [previous reconstruction](../work-native-polar-reconstruction/README.md). The Boolean report now follows from the geometry. The input uses rectangle exclusion, a restricted [grid and chord condition](NativeReplayPencil.lean), [finite projections and conjugacy](NativeReplayFinite.lean) and [rapid sequence tests](NativeReplayRapid.lean). All tests share the same marks.

* The [common conjugate argument](NativeReplaySeparation.lean) separates possible limits. [Alternating late terms](NativeReplayCompletion.lean) forces convergence of every Cauchy drawing from the fixed-rate condition. The imaginary square law and noncollapse of positive numerals follow by [agreement of names](NativeReplayFiniteRecovery.lean).
* Only one endpoint of each incident pair on the first radial needs to be reached. A second possible partner would give [two common rows](NativeReplaySpan.lean), contradicting rectangle exclusion. This gives full density.
* In the [point test](NativeReplayPointGround.lean#L13), the axis itself performs the integer computations. Its local conditions require signed literal readings and tests at zero and one successor step for addition and multiplication. A [positive cycle](NativeReplayApart.lean) would make one code read both zero and one. A convergent alternating sequence would then identify the unit with the origin. [Integer induction](NativeReplayConstructive.lean#L170) proves agreement of integer arithmetic, order, Gaussian term evaluation, strict comparisons and tolerance tests. The [forward implication](NativeReplayConstructiveGround.lean#L54) uses no Lean axioms. The converse goes through the recovered chart.
* [Secant observations](NativeReplayOutputLanguage.lean) use moves preserving incidence tests and a triangle with a unit vertical edge on one radial. Comparing its projected area in either orientation gives [the signed output everywhere](NativeReplayOutput.lean). At a collapsed chord the opposite rule forces zero. [Omitting this requirement](NativeReplayOutputControl.lean#L26) allows an arbitrary common value at the pole. The negative observation uses the full algebraic chart.
* [Selection](NativeReplaySelection.lean#L40) recovers complex dimension two in the earlier four-family comparison. The other branches retain their common-sampler convolution tests.

## What is in the solution

The 67 original proof registers remain present. The new 77 registers hold the table, 38 questions and 38 generated proofs. Three questions use the routes above and 35 [remove one conclusion](NativeReplayQueries.lean) in turn. [Numeral readings](NativeReplayStorageWire.lean) support replay of any accepted proofs. They give the point group, symmetries, arithmetic, two Boolean tables, anisotropy, two-sided inverses off zero, quadrance and point-line spread on their domains. The projected original cells follow exactly the unextended history.

[Two shortest proofs](NativeReplayAlternatives.lean#L95) recover address 3. One uses the chart and the other uses code agreement and the point tests. Changing this one proof changes one register throughout the cycle. Every signed observation and original cell still agrees. The deterministic generation rule fixes the stored history.

The [inventory](journal.json) includes the meanings, rules, premises and proof traces. These are finite proofs by rule indices. Lean proves the interpretation and rule validity externally. [Open work](foundation-progress.json) includes deriving the remaining geometric, step, convergence and secant conditions from weaker data and internalizing more of the proof system. The finite fixed-point theorem alone does not establish an unconditional unique primitive datum.

## Verification

Run here with the pinned Lean 4.29.1 installation.

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
python3 -B check_theorems.py
python3 -B check_journal.py
```

The [checkpoint](checkpoint.json) binds 51 mathematical modules and [five source reviews](reviews). The fresh build reuses pinned predecessor artifacts, checks direct dependencies, rebuilds the new sources in an empty directory and repeats the [audit](ReplayAxioms.lean). The [independent program check](check_journal.py) covers all 66 basis subsets and all possible single-step repairs.

The [index](theorems.json) lists 353 explicit theorems including 52 private ones. Of these 106 have no axiom dependencies. The [inventory](core-owners.json) includes generated declarations, with 960 entries, 697 classified as theorems and 515 entries with no axiom dependencies. The audit checks 21 designated proofs for empty axiom lists, 26 definitions, ten theorem statements and 38 proof paths. Five point criteria including `PointPair` exclude twelve external arithmetic and order operations. Natural and signed integer syntax remains. The time index in `PointRun` uses natural addition.

No Mathlib or Drk modules occur in the audited imports. No owned axioms or admissions are allowed. The complete reconstruction uses the prior Gaussian Cauchy completion, `propext`, `Classical.choice` and `Quot.sound`. The point theorem and new journal replay exclude the earlier numerical profile and kernel. The combined results reuse both in interpreting the original 30 claims.
