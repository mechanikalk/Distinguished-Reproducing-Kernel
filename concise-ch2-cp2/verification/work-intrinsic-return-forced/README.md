# What exact return selects

**Both algebraic kernels are determined entry by entry once the input relation and an admissible unit are fixed.** The [selection theorem](ReturnForcedRun.lean#L74) admits either incidence as input and allows duplicate row names via a correspondence. In scalar notation h is the recovered pairing and 1 denotes the marked unit.

| Output | Formula |
| --- | --- |
| Compact K | (1 + h)³ |
| Reciprocal L | (1 − h)⁻³ away from the pole, with the zero label at the pole |

The pole convention makes an algebraic table total. This result does not identify its domain with the analytic complex ball. [Evaluating again](ReturnForcedRun.lean#L79) works from the incidence of either output and recovers the same two tables. Both give the same quadrance and spread and read the unit on the diagonal spread test. A given output has one uniform reading. When the presentation changes, the preceding package proves the precise condition for retaining the tables across successful evaluations.

## How much evaluation is needed for the formulas?

The [one-cell experiment](ReturnForcedCell.lean#L51) starts with a binary incidence Q, marks e and o, and at least one incident pair. The seed labels incidences by o and the row at o by e. A trial uses a further point f. Its comparison procedure uses the existing rules for the axis, orientation, swapping, slides, stopping, paired tracks and saturation. The returned incidence must be exactly Q. For **one** partner s, all possible answers at (o,s) must be covered by finitely many rows, allowing synonyms. No numerical bound or measured unit is supplied.

[These conditions suffice](ReturnForcedCell.lean#L58) for retention of the seed, full comparison, the unique uniform unit of this table and both formulas. The reciprocal table is obtained by shifting the probes. [Every productive reply](ReturnForcedGap.lean#L75) from this seed agrees and allows growth from every singleton. [Existence of such an experiment](ReturnForcedGap.lean#L38) is equivalent to the earlier, weaker marked geometry.

The key obstruction is a failure of scalar commutativity. Suppose xy = a and yx = b with a ≠ b. [Shifting by a numeral](ReturnForcedFiniteShift.lean#L39) produces an answer w ≠ 1 at the *same* cell with

    w (ny + a) = ny + b.

Cancellation forces identical shifts for equal answers. Distinct numerals give different rows, so [any finite cover can be escaped](ReturnForcedFiniteConflict.lean#L65). This [forces commutativity](ReturnForcedFiniteConflict.lean#L89) and [recovers the comparison laws](ReturnForcedFiniteKeep.lean#L38). The proof uses the arithmetic already recovered up to this point, before commutativity is available.

## What more does continued growth require?

With the one-cell experiment established, [the exact remaining test](ReturnForcedRepeat.lean#L78) is the following.

> For every axial target a other than o, there is a paired motion (P,R) and an intermediate point b with P(e,b) and P(b,a).

The *same* P is used twice. The pair can depend on a. Its two components preserve alignment and jointly preserve and reflect incidence. The [definition](ReturnForcedRepeat.lean#L39) mentions no scalar operations. On this class of inputs it is equivalent to each of the following.

* The joint geometric condition on Q.
* The paired walks with their crossed comparison tests.
* A single-anchor probe condition. Any linked probe that succeeds on outputs from (x,e) and (e,e) must also succeed for outputs from (z,e) and (e,z) for some z.
* Extension of every pair {e,x} under the finite growth law, hence extension of every nonempty finite batch.

Here a finite extension has specific content. It includes the old points and their outputs. A diagonal output with a fresh row bounds that whole step. Each ordered pair of old outputs gets a distinct fresh storage row whose comparisons against that bound recover the probes and both orders of the old comparison. This is stronger than adding a new point.

The [closed counterexample](ReturnForcedExamples.lean#L38) has a successful one-cell experiment, both formulas, the unit, every paired crossing and extension of each singleton. It fails the universal pair extension law, the two-step test and the joint condition for every choice of marks. This separates the two requirements. It does not rule out a derivation from a richer meaning of preservation and growth.

## Two equivalent descriptions of the full condition

[The equivalence](ReturnForcedRun.lean#L71) holds for any binary relation. The [geometric side](forced-inputs.md) asks for marks witnessing symmetry, axial walks, a representative on the axis for each pattern of axial incidences, ordinary symmetries moving points into alignment, and one motion moving the exceptional point o to a different row while preserving and reflecting agreement of projections in every live direction.

* These conditions [distinguish the marks and supply a calibrated displacement](ReturnForcedMotion.lean#L82) using [the origin argument](ReturnForcedMotionOrigin.lean#L51) and [the calibration construction](ReturnForcedMotionShift.lean#L60). Projection coverage is part of the input.
* [Addition](ReturnForcedExchange.lean#L457) and [exchange](ReturnForcedExchange.lean#L552) are established before the special transverse symmetry. [Matching perpendicular directions](ReturnForcedNormal.lean#L119), [a common neighbour alternative](ReturnForcedSplit.lean#L36) and [addition of comparisons](ReturnForcedMerge.lean#L87) yield [a swap](ReturnForcedSwap.lean#L82). This [derives the transverse turn](ReturnForcedTurn.lean#L37) previously required separately.

The [evaluation side](ReturnForcedRun.lean#L57) permits either polarity and uses distinct names on the chosen axis. Its [trial](ReturnForcedRun.lean#L43) requires the prescribed evaluation, reproduction of incidence and extension of {e,x} for every x. The [reduction](ReturnForcedFiniteTrial.lean#L61) supplies productivity, retention and extension of every nonempty finite batch. No separate one-cell bound or common contact is needed here.

## Scope

The [closed positive example](ReturnForcedExamples.lean#L65) supplies a countable solution with no hypotheses. [Finite records](ReturnForcedRun.lean#L89) include the joint condition, both evaluations, the universal equivalence, the two-step characterization and the rule for recording further propositions. These proofs do not derive Lean's rules of inference.

Three questions remain distinct. Can the evaluation procedure and the storage requirement be derived from the intended minimal reproduction principle? Are all successful input relations equivalent up to change of names and polarity? What forces the analytic scalar field and the complete CH² and CP² geometries? No classification by families is used here.

## Verification

The [inventory](forced-inventory.md) lists 124 theorem statements and 11 definitions in 23 modules, including generalizations of earlier proofs. Lean 4.29.1 reports empty axiom lists for all 135. The [replay log](forced-replay.log) records 8,739 submitted declarations including 6,659 proofs, plus 102 generated recursors. An initially empty kernel checked all 8,841 at trust level zero and rejected a deliberately corrupted proof. The log's membership checks concern proof verification results. The finite records theorem above concerns the propositions themselves.

The [dependency audit](forced-audit.json) excludes Mathlib, quotient primitives, opaque declarations, placeholders and Lean's three standard axioms from the checked dependencies. The abstract results use 6,355 declarations without the concrete model fields. The geometric condition expands to 14 project definitions, two structures with their constructors and 13 logical declarations. The two-step test has 19 dependencies, the one-cell experiment 73 and the full evaluation test 102. None of these three definitions supplies a target power or signed formula.

The [historical ledger](forced-history.json) keeps 4,908 of 7,343 earlier statements accounted for. There are still 2,435 open. The new results receive no automatic credit against those earlier statements.

Run the offline integrity and inventory checks, including the [preceding package](ReturnPolarity.zip), with

~~~sh
python3 -B check_forced.py
~~~

For a fresh combined proof replay with the local Lean installation and compiled predecessors in [lean_path.txt](lean_path.txt), use

~~~sh
ulimit -s 65520
python3 -B replay_forced.py
~~~

The elaborator imports local modules. The fresh kernel starts with zero imports and checks the required declarations again. This depends on Lean's proof theory and kernel implementation.
