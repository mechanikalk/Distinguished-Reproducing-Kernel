# Projective measurement and arithmetic from a reproduced table

[SharedEdge.decode](NativeWholeSingle.lean#L51) starts with marked incidence geometry and one specified contact shared with its reconstruction. [Reproduces.decode](NativeWholeRecovery.lean#L38) starts with a marked, occupied table that the update reproduces exactly. Both routes give the same geometric calculation.

1. Project the unit from one point to the other and back. The result is the project's complementary spread.
2. Complete that point to the unit by the incidence construction of a sum. The remaining point is the quadrance.
3. Either **complete graph** determines sum, difference, product, reciprocals away from zero, powers at generated indices, conjunction and disjunction on bits, and both signed kernels.

The [proof guide](whole-return.md) explains the constructions, their hypotheses and the remaining selection question. The [Lean entry point](NativeWholeBook.lean) incorporates the results into the existing proof levels. The [theorem index](theorems.json) gives the statements and axiom reports. The [scope inventory](foundation-progress.json) records open propositions.

## What the update adds

This separate extension of the [previous projection construction](../work-native-complete-sweep/README.md) uses the symmetries of **every label** in the input. The new update has no column copying rule, specified number of projections, perpendicularity test or power index. It requires a common return for synchronized readings. This requirement matters. [Every positive generated power](NativeWholeClassification.lean#L63) has exactly the same label-preserving correspondences under the candidate hypotheses. One update returns the same table for all of them. Only the cubic table already agrees with that output.

| Question | Lean proof |
| --- | --- |
| What is required at the outset? | [IncidenceSite](NativeWholeSite.lean#L27) and [Feedback](NativeWholeFeedback.lean#L30), or [SharedEdge](NativeWholeSingle.lean) |
| Why two perpendicular observations? | [Scan](NativeWholeScan.lean), [reversals](NativeWholePerp.lean), [completion](NativeWholeFinish.lean) |
| Why does multiplication commute? | [Common return](NativeWholeUniform.lean) and [cancellation](NativeWholePin.lean) |
| What is available with the earlier update? | [Decisive and functional inputs](NativeWholeWitness.lean) |
| Does the empty table work? | [Nonemptiness and stability](NativeWholeExistence.lean) |
| What fixes the choice of labels? | [Symmetries](NativeWholeSymmetry.lean), [selection](NativeWholeClassification.lean) and [relative uniqueness](NativeWholeRecovery.lean) |
| Where do the proofs reappear? | [WholeReport](NativeWholeReport.lean), [membership](NativeWholeBook.lean), [signed drawings](NativeWholeDrawing.lean) |

## Verification

Run these commands in this directory with the recorded predecessor artifacts and Lean 4.29.1 available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command compiles the 36 new modules with warnings as errors in a fresh directory, reusing verified predecessor artifacts. It repeats both collectors and compares their outputs. The [ownership audit](WholeAxioms.lean) reports no Mathlib or Drk import on this path and empty axiom lists for all 244 local declarations, including 180 elaborated theorems. The [kernel replay](KernelReplay.lean) checks all 169 explicitly stated theorems and their dependencies from an empty environment at trust level zero. The kernel checks 10,008 submitted declarations and generates 224 further recursors.

The [dependency checks](check_boundary.py) isolate 151 theorem proofs without Lean's natural numbers. Of those, 150 also avoid the later coverage and settling assumptions. The remaining 18 theorems outside the 151 involve proof levels, support or closed drawings. The replay still relies on Lean's type theory, kernel rules and the hypotheses in each statement.
