# Quadrance, spread and arithmetic from a projective relation

The [Lean entry point](NativeGenerationDual.lean) extends the
[direction recovery copy](../work-native-direction-recovery/README.md).
The new proofs live in `Concise.NativeIncidenceDiagram.LocalBook.Profile`
and its `Generation` namespace.

Start with **[Planar.bootstrap](NativeGenerationPlane.lean)** for a relation
with two marked points, or **[State.arithmetic](NativeGenerationState.lean)**
for a signed table by itself. Each compact reading recovers addition,
subtraction, multiplication, powers on counted exponents, the two bit
operations and two-sided inverses of nonzero scalars. These are conditional
theorems. The [proof guide](symmetry-generation.md) explains the inputs,
the half-unit example and the distinction between a relation and its motions.

| Question | Proof |
| --- | --- |
| How does a projective proportion give both readings? | [measure_iff](NativeGenerationMeasure.lean) |
| Where do addition, multiplication and reflection come from? | [Slides](NativeGenerationShiftCore.lean), [column maps](NativeGenerationDilation.lean), [transposition](NativeGenerationTranspose.lean) |
| Which test forces a cubic response? | [Curve](NativeGenerationShape.lean), [curve_iff](NativeGenerationRescale.lean) |
| How do line labels determine every entry? | [calibrate_probes](NativeGenerationProbes.lean), [calibration_iff](NativeGenerationCalibration.lean) |
| What detects the two orientations? | [equator_iff](NativeGenerationEquator.lean), [candidates](NativeGenerationCalibration.lean) |
| What else is needed for the supported solution? | [Verified](NativeGenerationCriteria.lean), [generation_report](NativeGenerationReport.lean), [supported_generation](NativeGenerationSolution.lean), [exact_table](NativeGenerationDual.lean) |

## Reproduce the checks

Run in this directory with the pinned Lean 4.29.1 compiler and the earlier
compiled copies present.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py --rebuild
```

The [theorem inventory](theorems.json) lists 218 explicit proofs across
34 modules, including 15 private proofs. The [ownership inventory](core-owners.json)
checks all 363 local declarations. Both inventories have empty axiom lists.
The entry point has no Mathlib or Drk import in its import closure.

| Empty kernel environment | Roots | Submitted | Extra recursors |
| --- | ---: | ---: | ---: |
| Incidence and observation definitions | 24 | 64 | 12 |
| Measurement definitions alone | 3 | 58 | 8 |
| Table criterion and the two derived readings | 3 | 107 | 15 |
| Further definitions including the solution criterion | 12 | 151 | 17 |
| Public proofs independent of Lean natural numbers | 193 | 1,469 | 49 |
| All public proofs | 203 | 5,018 | 127 |

The six [replays](kernel-replay.json) overlap. Each starts at trust level
zero with no declarations or imports. The last family covers every private
proof as well. Of the 193 public proofs free of `Nat`, 190 also avoid
coverage and selected limits. The other three involve `Verified`. The ten
remaining public proofs connect to the numbered solution levels.

See the [dependency checks](check_boundary.py) and [scope](foundation-progress.json).
The proof calculus and kernel remain external. An empty axiom list does
not turn the hypotheses of an implication into proved facts.
