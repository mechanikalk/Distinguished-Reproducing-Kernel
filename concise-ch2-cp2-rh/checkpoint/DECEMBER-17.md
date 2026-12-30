# What changed since December 17?

**The same tables pass both tests.** Take any relation $Q$. Lean proves the following [equivalence](RHMotionComparison.lean#L33).

* There is some reference at which $Q$ satisfies the December 17 local tests.
* The table has a positive entry and satisfies [both return equalities](../directional/README.md#what-is-required-of-the-table).

In fact, the second statement [recovers the old tests at every unit](RHMotionComparison.lean#L13). This also explains why the earlier proof can still occur inside today's selection proof.

## Where the three motion conditions occur

The [December 17 theorem](../recovery/RHRecoveryTests.lean#L42) took local tests as arguments. The [step test](RHCheckpoint.lean#L15) is equivalent to a unit displacement everywhere together with preservation and reflection of agreement. In the [shared output test](RHCheckpoint.lean#L51), comparing a point with itself produces a perpendicular output.

In [the present theorem](../directional/RHDirectionalSelection.lean#L21), one positive entry and two return equalities are the input. For each unit, a common second reference works at every point. Displacement, perpendicular output, and preservation and reflection of agreement all follow. The same input [selects the cubic graphs](../directional/RHDirectionalSelection.lean#L62).

The two proofs of the equivalence serve different purposes. The [forward calculation](../directional/RHDirectionalForward.lean#L39) gives [the tests and motions together](RHBeforeSelection.lean#L40) before selecting a solution. The converse uses [the earlier characterization](RHBeforeSelection.lean#L162) and [the reverse implication for the two equalities](../directional/RHDirectionalReverse.lean#L83). The forward calculation does not depend on that converse.

## Why the shorter equation matters

The [definitions of direction and agreement](../Directions.lean#L8) let us ask whether a point belongs to a direction and agrees there with its reference. The boxed law says that passing this test is equivalent to equality of the two complete rows. It describes **recognition**. The return equalities also specify **how to evaluate** a pair and a whole family of directional readings.

The [four-point example](../normalize/RHNormalizeFour.lean#L20) uses the subsets of a two-element set. Contact means nonempty intersection. [Lean proves](RHMotionComparison.lean#L60) that recognition and its exact iteration hold, yet the two return equalities cannot both hold. The example has a positive entry. Excluding the null table alone cannot resolve the distinction.

The remaining foundational question is what fixes that evaluation in the intended principle of exact reproduction. Equivalence to the December 17 tests settles the comparison between formal versions. It leaves that question open.

## Verification

[The independent replay](../verification/motion-comparison/replay.txt) checks 4,950 declarations plus 36 generated recursors and records 4,050 complete statements. All three new theorems have empty axiom lists. The [inventory](../verification/motion-comparison/inventory.json) checks the archived statements and dependencies against the earlier directional replay. The [checker](check_comparison.py) pins the December 17 source from commit `a8c003292` and compares its test formula with both occurrences here. The forward recovery and motion proofs are checked separately for any use of the selected solution, the reverse implication or proposition recording.

From the project root use `python3 -B checkpoint/check_comparison.py --inventory` to verify the stored evidence. A fresh replay uses the same audited base as the [directional proof](../directional/README.md#verification). Once it is available, run `python3 -B checkpoint/check_comparison.py` and then `python3 -B checkpoint/check_comparison.py --compare` with the single-worker guard.
