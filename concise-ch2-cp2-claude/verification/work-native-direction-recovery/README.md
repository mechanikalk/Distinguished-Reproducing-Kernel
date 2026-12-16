# From projective incidence to arithmetic

This [separate Lean copy](NativeDirectionDual.lean) extends the
[projective basis](../work-native-projective-basis/README.md) through its
pinned compiled entry point. All mathematical sources added here use the
namespace `Concise.NativeIncidenceDiagram.LocalBook.Profile` or its
`Direction` subnamespace. The [mathematical note](direction-recovery.md)
gives the geometric half example, the proof order and the hypotheses.

| Question | Lean entry |
| --- | --- |
| What is supplied? | [PlaneData](NativeDirectionPlane.lean), [Sweep](NativeDirectionIncidence.lean) |
| How do both measurements arise? | [PlaneData.recover and geometry_iff](NativeDirectionGeometry.lean) |
| How is a half found? | [midpoint_panel and Observed.half](NativeDirectionHalf.lean) |
| Can one untagged reading recover both? | [Mobile.read and Observed.solution](NativeDirectionRead.lean) |
| What can be computed on points? | [Observed.counting](NativeDirectionCount.lean), [Observed.compute](NativeDirectionArithmetic.lean), [power laws](NativeDirectionPower.lean) |
| What can symmetry distinguish? | [Observed.orbits](NativeDirectionRadius.lean), [SignComparison](NativeDirectionSigns.lean) |
| What recovers the entire signed table? | [calibrate and Raw.solution](NativeDirectionTable.lean), [Raw.recover](NativeDirectionGeometry.lean) |
| Where is the quarter-turn selected? | [turn_iff and Raw.two](NativeDirectionSelect.lean), [two_orientations](NativeDirectionOrient.lean) |
| How are earlier propositions returned? | [returns_iff](NativeDirectionReturn.lean), [DirectionReport](NativeDirectionReport.lean), [supported_direction](NativeDirectionSolution.lean), [Returns.solution](NativeDirectionDual.lean) |

## Verification

Run these checks from this directory with the recorded Lean 4.29.1
toolchain and earlier compiled copies in place.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command rebuilds all 34 new mathematical modules in an empty
directory against the recorded earlier dependencies, regenerates both
inventories and compares them with the checkpoint. The collectors
[DirectionAxioms](DirectionAxioms.lean) and [KernelReplay](KernelReplay.lean)
import Lean for auditing. The mathematical entry point imports no Mathlib
or Drk. No new external library is needed.

The [source theorem index](theorems.json) contains 218 explicit proofs.
The [ownership inventory](core-owners.json) includes all 367 declarations
owned here, including compiler-generated declarations. Every owned
declaration has an empty Lean axiom list. The [dependency check](boundary.json)
tracks which results are independent of numerical types, the earlier
three repair conditions and the limit tests.

| Empty-environment replay | Roots | Submitted declarations | Additional recursors |
| --- | ---: | ---: | ---: |
| Incidence definitions | 10 | 41 | 9 |
| Other definitions | 16 | 147 | 16 |
| Proofs independent of built-in natural numbers | 205 | 1,294 | 46 |
| All public proofs | 216 | 4,750 | 120 |

Each [replay](kernel-replay.json) starts from an empty kernel environment
with trust level zero. The public proof closure includes both private
proofs. Of the 205 proofs free of `Nat`, 203 also avoid stream coverage
and selected limits. The other two compare those tests with the earlier
table criterion. The 11 remaining public proofs compare the earlier
numbered levels or solution. The four replay families overlap.

The [scope record](foundation-progress.json) lists the open inputs.
Lean still supplies its kernel and underlying logic. Empty axiom lists
do not discharge theorem hypotheses.
