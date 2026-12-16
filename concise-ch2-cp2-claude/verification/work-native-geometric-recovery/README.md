# Joint selection and geometric recovery

[NativeGeometricRecovery.lean](NativeGeometricRecovery.lean) imports the native proofs. Start with [the simultaneous certificate](phase-recovery/NativeSimultaneousSolution.lean). Its main results are `certificate_iff`, `unique_solution`, `simultaneous` and `unique_carrying_solution`, under `Concise.NativeSimultaneousSolution`.

## How simultaneous constraints select an operation

Take an arbitrary binary operation B on points. Impose two tests.

1. Every point with a constant signed kernel row acts as a two-sided identity.
2. Projection onto any entering direction of an admitted event commutes with B.

[NativeIntrinsicSum](phase-recovery/NativeIntrinsicSum.lean) proves that the first test alone allows returning the first nonzero argument. The second alone allows always returning the first argument. Together they determine addition. In coordinates, projections onto the two axes force B((a,0),(0,b)) to equal (a,b). Projecting this equation onto the diagonal for inputs (2a,0) and (0,2b) determines the sum on the diagonal. Projecting again determines both components of B on arbitrary points. The tests mention no preferred axis, associativity, continuity or linearity. The proof uses the available axis and diagonal events.

For scalar maps the observable tests are commutation with every return and preservation of the kernel projections for the same events. [NativeSelectedEvents](phase-recovery/NativeSelectedEvents.lean) shows that the phase-one companion passes every return test yet fails the joint test. A single sign of events suffices here because a kernel foot already uses both signs. The proof makes no minimality claim for the projection tests alone.

## What was already selected

The earlier [four-family comparison](../../Concise/FourFamilySelection.lean) and [uniqueness certificate](../../Drk/Papers/NoFreeParameters/ConstructedSelectionUniqueness.lean) rule out the specified real homogeneous powers, quaternionic candidates and octonionic cubic under their respective reproduction conditions. [Chart admission](../../Concise/ChartAdmission.lean) and [Geometry](../../Concise/Geometry.lean) establish selection of complex dimension two for the unit anchor and zero trace of the same trace-shifted generator. The older [generator identification](../../Drk/Papers/NoFreeParameters/SelectedGeneratorIdentification.lean) determines the phase and action for an entering frame.

In this continuation [NativeJointSelection](phase-recovery/NativeJointSelection.lean) proves nonempty joint admission exactly in dimension two over the completed native scalar field. Admission on one face implies admission on both for the same ordered pair. The noncompact proof uses the open chart. The phase is unique for a given entering anchor and action. All unit phases occur as the input varies. The two comparison directories [chart-comparison](chart-comparison/NativeChartJointSelection.lean) and [selection-bridge](selection-bridge/README.md) relate the native results to the earlier complex chart, finite sections, families and histories. They retain Mathlib and Drk. The native entrypoint omits them.

## What the equations yield

| Proof | Conclusion |
| --- | --- |
| [Signed family and history](section-faithfulness/SIGNED-FAMILY.md) | A unique family and a unique history per generated, admitted input. The kernel returns unchanged and the entire state has exact period four. |
| [Operator tests](phase-recovery/NativeIntrinsicOperators.lean) and [arithmetic](phase-recovery/NativeIntrinsicArithmetic.lean) | Scalar maps are selected among all point maps. Composition gives multiplication, the identity gives one, and kernel adjointness determines conjugation. The right preimage condition has a solution, forces a left inverse and determines the reciprocal for a nonzero map. Zero is totalized separately. Two-coordinate anisotropy follows in this model. |
| [Axis construction](phase-recovery/NativeAxisConstruction.lean) and [field](phase-recovery/NativeAxisField.lean) | Kernel feet and a calibrated frame recover addition, negation, subtraction, multiplication, natural powers, conjugation and inversion on marks, together with the point group. |
| [Joint solution](phase-recovery/NativeGeometricFixedPoint.lean) and [reproduction](phase-recovery/NativeReproduction.lean) | Every specified family has a unique arithmetic extension in each presentation. Any admitted unit direction reads the same coefficient. The resulting operations reproduce the two kernels, the generation and admission predicates, the entire output relation and the semantics of every closed formula in the typed language. |
| [Measurements](phase-recovery/NativeAxisMeasurement.lean) and [signed geometry](section-symmetry/NativeCompletedQuadranceSymmetry.lean) | The retained and discarded parts of the perpendicular projection determine quadrance and point-line spread. They agree with the kernel readouts and sum to one on nonnull pairs. Compact-chart probes and duality suffice for both signs. The noncompact homogeneous form has a null boundary. |
| [Section reconstruction](section-completeness/NativeSectionReconstruction.lean) and [symmetries](section-symmetry/NativeSectionSymmetryRecovery.lean) | Unique limits, dense finite rows, and faithful evaluation on the Gaussian ball for the energy completion. The rotation and reflection actions extend with their isometry and covariance laws. |
| [Membership](section-faithfulness/MEMBERSHIP.md) | The five earlier scalar formula–proof pairs and the original joint pair can occupy the same generated input and persist through the entire history. |

`Events` quantifies the existing relation on every generated, admitted input. Evaluating at the constructed seed forces a nonzero output on each face. `Certificate` adds proved consequences without restricting that family predicate. Its dimension and generator fields concern the fixed search space. The uniqueness statement concerns the family and operations, not a stationary event state.

## Remaining foundations

The results fix the Gaussian Cauchy construction, the candidate search, the joint relation and its input domain. Admission includes the canonical incoming kernel. The return equations exclude the zero output within this model. They leave the derivation of the model itself open. Agreement of the two recovered interpretations uses a proof in that model.

The six codes are included in additional initial cells and checked with previously proved soundness. They are not generated from an arbitrary initial state. A Lean proof field, semantic agreement for a formula and a stored proof numeral are three different claims. The other consequences would need their own encoding or a general derivation. The original positive-measure exclusions for the other three families still require a native treatment. Full identification of the infinite section completion with the old analytic model also remains open. See [foundation-progress.json](foundation-progress.json).

## Verification

From the separate concise project root, run

```sh
python3 -B verification/work-native-geometric-recovery/check_entrypoint.py
python3 -B verification/work-native-geometric-recovery/check_entrypoint.py --rebuild
```

The first command rehashes sources, strict receipts, artifacts, evidence and inherited preservation pins, then recompiles the entrypoint. The second compiles all 48 new native mathematical modules and their entrypoint into a fresh directory, excluding prior artifacts from this continuation. Both use the recorded Lean 4.29.1 installation and cached external prerequisites. The 11 Mathlib comparison modules have separate strict receipts.

[Core ownership](core-owners.json) covers 1,484 declarations including 1,111 Lean theorem declarations. [Comparison ownership](legacy-owners.json) covers 158 declarations including 116 theorem declarations. These counts include generated declarations. They do not count independent mathematical claims. Both collectors reject new axiom declarations and dependencies outside `propext`, `Quot.sound` and `Classical.choice`. The core collector additionally rejects any Mathlib or Drk import. It imports Lean itself for inspection. All three dependencies occur in the main result. There is no claim of axiom-free closure.

[Checkpoint](checkpoint.json) binds both inventories, the strict build records, [independent reviews](reviews) and the previous checkpoint. [Preservation](reviews/preservation.json) covers the earlier source snapshot, with the recorded metadata-only difference in one .DS_Store file. All continuation sources live under this directory.
