# Projective reconstruction from whole-table comparisons

This independent extension of [paired actions](../work-native-paired-actions/README.md) derives quadrance and the complementary spread from projective comparisons. **Either full reading alone recovers the seven operations and the same compact response.** The input can have different output labels.

Start with [the proof guide](projective-balance.md) for the two reference comparisons, the conditions on the orbit and a competing table. [The Lean entrypoint](NativeProjectiveBalanceDual.lean) imports all 40 mathematical modules. The original development is unchanged.

| Question | Checked result |
| --- | --- |
| How do two projective comparisons determine the stopping value? | [endpoint and transfer_stop](NativeProjectiveBalanceWalk.lean) |
| How much incidence must return? | [reflects_iff](NativeProjectiveBalanceOrbit.lean) |
| When does the response reproduce the compact datum? | [stable_orbit, stable_exists](NativeProjectiveBalanceAxis.lean) |
| Can either metric graph compute arithmetic? | [Stable.measurements, Stable.both, Stable.arithmetic](NativeProjectiveBalanceAxis.lean) |
| What is unique if two inputs share a reading? | [Stable.shared and Stable.closure](NativeProjectiveBalanceSelection.lean) |
| When does every original label return? | [fixed_iff, fixed_datum](NativeProjectiveBalanceReturn.lean) and [whole_motion](NativeProjectiveBalanceCharacterization.lean) |
| What survives removal of all but two output labels? | [Fixed.gap, Fixed.actions, Fixed.expand](NativeProjectiveBalanceBinary.lean) and [Returns.unique](NativeProjectiveBalanceCorrespondence.lean) |
| Why do the same symmetries allow a competing table? | [first_obstruction](NativeProjectiveBalanceObstruction.lean) |
| Where do the conditional propositions reappear? | [Report](NativeProjectiveBalanceReport.lean), [supported solution](NativeProjectiveBalanceSolution.lean), [closed drawings](NativeProjectiveBalanceDual.lean) |

## Verification

The [theorem index](theorems.json) records the 196 explicit statements, their locations and axiom lists. The [ownership inventory](core-owners.json) includes generated declarations. All 272 owned declarations have empty axiom lists. The audit found no Mathlib or Drk imports. The geometry-only group of 184 theorems has no dependency on Lean's natural numbers, coverage or settling. The support and drawing group uses the earlier development, including natural number indices.

Run these checks from this directory with the recorded compiler and prior native artifacts available.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command rebuilds the 40 new modules in a temporary directory and compares both inventories, including [seven kernel replays](kernel-replay.json). The largest replay starts with an empty environment at trust level zero and checks 6,631 declarations plus 152 generated recursors. [Dependency checks](boundary.json) distinguish hypotheses, definitions and theorems used later to identify the recovered objects. [Scope and open problems](foundation-progress.json) records the limits of this result. The logical rules of the Lean kernel remain part of the verification.
