# Projective arithmetic from a table of relationships

This separate Lean development continues the [synchronized motion work](../work-native-table-response/README.md). The [proof guide](paired-actions.md) traces the construction, [theorems.json](theorems.json) inventories the 215 new theorems and [foundation-progress.json](foundation-progress.json) records the hypotheses and open goals.

## Main result

Start with the earlier synchronized motion law. Lean derives a frame of paired row and column actions. It constructs quadrance and complementary spread using only those actions, slides and incidence tests. Given either full reading, one can reconstruct addition, subtraction, multiplication, powers with marked exponents, conjunction and disjunction on the two idempotents, and reciprocals of nonzero scalars.

The determination of the labels is a separate result. With synchronized motion, exact reproduction of the whole table is equivalent to checking the finite chord balance on **every output at the one cell** \((e,e)\). The uncubed example passes the motion and arithmetic tests and fails that balance.

| Result | Lean statement |
| --- | --- |
| Frame from synchronized motion | [motion_frame](NativePairedActionsUnmeasured.lean) |
| Arithmetic and both ratios before testing the unit cell | [motion_arithmetic](NativePairedActionsSelection.lean) |
| Equivalence of the local test and global reproduction under synchronized motion | [unit_iff](NativePairedActionsSelection.lean) |
| Inversion of active motions and diagonal anisotropy | [Frame.reciprocal and Frame.anisotropy](NativePairedActionsLaws.lean) |
| Direct computation of the readings | [Sound.ratios, Sound.distance and Sound.angle](NativePairedActionsRatios.lean) |
| Arithmetic and bit operations | [Frame.operations](NativePairedActionsOperations.lean) and [Input.calculates](NativePairedActionsArithmetic.lean) |
| Unique completion from either reading under the partial input hypotheses | [Input.feedback](NativePairedActionsReturn.lean) |
| Recovery at every supported level | [pairedActions_report](NativePairedActionsReport.lean), [supported_pairedActions](NativePairedActionsSolution.lean) and [closed_solution](NativePairedActionsDual.lean) |

Uniqueness is pointwise agreement on the same carrier for a shared reading. The earlier geometric or motion conditions are still hypotheses. Deriving them and the unit test from primitive self-preservation, constructing the full complex realization and justifying coverage and settling remain open.

## Verification

The [entry point](NativePairedActionsDual.lean) has no Mathlib or Drk imports. The [ownership audit](core-owners.json) finds empty axiom lists for all 328 declarations owned by these 54 mathematical modules. This includes all 215 source theorems. The [dependency audit](boundary.json) finds 204 proofs independent of Nat, Int and List. Of these, 120 are also independent of Bool. The 11 remaining proofs connect to the earlier numbered solution and its reports.

Seven [kernel replays](kernel-replay.json) start with zero imports, zero declarations and trust level zero. The full run submits 6,420 declarations and the kernel generates 151 further recursors. This checks Lean proof terms with their hypotheses. It leaves Lean's own type theory and checking rules in use.

Run the checks in this directory with the pinned compiler and preceding artifacts. The last command compiles all 54 new modules into an empty temporary directory and repeats the inventories.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
