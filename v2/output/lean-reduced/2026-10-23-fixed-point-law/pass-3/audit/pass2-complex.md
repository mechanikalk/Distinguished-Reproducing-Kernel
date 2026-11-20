# Pass 2: complex selection and generator reduction

All edits apply only to the reduced source copy. The original working tree and the preserved first-pass package remain unchanged. Retained declaration statements and proof bodies were kept verbatim. Imports and namespace/section setup were narrowed to the retained proofs. No new hypothesis or replacement theorem was added.

## ActualGeneratedCarrier.lean

**Retained:** `kernel_return_of_actual_output`, `unitary_of_actual_output`, `quadratic_of_actual_output`, `pair_span_eq_top_of_actual_output`, `dimension_two_of_admitted_state_of_trace`.

**Removed:** `dimension_le_two_of_admitted_state`, `dimension_two_of_admitted_state_of_euler_determinant`, `dimension_two_of_admitted_state_of_independent_pair`, `homogeneousPairCarrier`, `homogeneous_eq_top_of_actual_output`, `homogeneous_eq_top_of_admitted_state`, `homogeneous_eq_top_of_pair_span`, `homogeneous_eq_top_of_reproductive_branch`, `lineVector`, `pair_span_eq_top_of_admitted_state`, `pair_span_eq_top_of_reproductive_branch`, `tangentLift`.

## CommutatorSelection.lean

**Retained:** `pairBlock`, `tangentGenerator`, `pairBlock_mulVec`, `tangent_trace`, `balanced_generator_eq_pairBlock`, `pairBlock_image_mem`, `pair_span_eq_top`, `dimension_le_two`.

**Removed:** `balanced_ch2_is_single_commutator`, `dimension_two`, `dimension_two_of_actual_return`, `dimension_two_of_euler_determinant`, `dimension_two_of_existing_scalar_return`, `displacement`, `displacement_commutator`, `double_commutator_tangent`, `stabilizer`, `stabilizer_tangent_action`.

## ConstructedSelection.lean

**Retained:** `unit_trace_branch_iff_dimension_two`, `unit_trace_admission_iff_dimension_two`.

**Removed:** `dimension_le_two_of_exact_event`, `dimension_two_of_exact_event`, `implemented_history_eq_selected_sector`, `implemented_recursive_evaluation_certificate`, `reproductive_branch_iff_dimension_two`.

## SelectedGeneratorIdentification.lean

**Retained:** `unit_pairing`, `unitary_normSq`, `recoveredCompanion`, `recoveredPhase`, `pair_trace_zero`, `pairing_swap`, `recovered_formula`, `recovered_orthogonal`, `generator_recovered`, `recovered_eq_companion`, `recoveredPhase_norm`, `generator_eq_sharedReturn`, `phase_unique`, `selected_admitted_identification`.

**Removed:** `exists_unique_phase`, `recoveredPhase_of_companion`, `selected_branch_generator`, `selected_branch_identification`, `selected_branch_kernel_and_sections`.

## GlobalReturnSelection.lean

**Retained:** `Coordinate`, `Kernel`, `returnedKernel`, `canonical_nonzero`, `proposal`, `ch2_proposal`, `ch2_branch`.

**Removed:** `actual_output`, `canonical_kernel_return_of_reproductive_branch`, `carriage`, `dimension_le_two_of_reproductive_branch`, `dimension_two_of_reproductive_branch`, `euler_half_return_of_reproductive_branch`, `exponential_formula_of_reproductive_branch`, `higher_dimension_no_branch`, `quadratic_of_reproductive_branch`, `quarter_return_of_reproductive_branch`, `unitary_of_reproductive_branch`.

## QuadraticCommutatorSelection.lean

**Retained:** `idempotent_trace_ne_neg_half`, `det_ne_zero_of_shifted_quadratic`, `dimension_le_two`, `dimension_pos_of_nonzero_anchor`, `dimension_pos_of_unit_anchor`, `dimension_eq_two_of_trace_zero`, `dimension_two`.

**Removed:** `dimension_eq_two_of_independent_pair`, `dimension_two_of_intertwined_return`, `dimension_two_of_represented_return`.

## ReturnConstructionConnections.lean

**Retained:** `dimension_two_of_positive_commutator`.

**Removed:** `dimension_two_of_actual_represented_return`, `representedFlow`, `representedFlow_formula`, `representedFlow_hasDerivAt_zero`, `representedFlow_zero`, `represented_quadratic_of_scalar_conclusions`.

## Import reductions

- `CommutatorSelection`: replaced the alternative trace-flow, determinant, and balanced-return project imports with direct Mathlib imports needed for the pair/rank/trace algebra.
- `GlobalReturnSelection`: retained only `GlobalReturnSuccessor`; prior branch consequences are superseded in this paper closure by the unchanged `ActualGeneratedCarrier` output lemmas.
- `ActualGeneratedCarrier`: now imports `KernelReturnRigidity` directly, since it no longer arrives through the discarded return-wrapper chain.
- `ConstructedSelection`: removed `GeneratedSectionPresentations`; the two retained existence/necessity proofs need only `ActualGeneratedCarrier`.
- `SelectedGeneratorIdentification`: directly imports `ActualGeneratedCarrier`, `IntrinsicPhaseSuccessor`, and `SectionPresentationTransport`.
- `QuadraticCommutatorSelection`: removed `CarrierIntertwiningConnections` and the represented-return alternatives.
- `ReturnConstructionConnections`: retained its single positive-dimension algebraic lemma, with no represented operator setup.

## Coordination and validation

No build was run by this editing agent. The combined package build must validate imports and elaboration after the other branches are reduced. At this edit stage, old modules such as `PairReturnTransversality`, `ActualReproductiveSuppliers`, and `BackwardReturnSelection` can still refer to removed alternative helpers; the final compiled dependency closure determines whether those files remain or are pruned.

The simple source-block verification reported 0 mismatches. `QuadraticCommutatorSelection.dimension_two` is temporarily retained while the remaining jet/return wrappers are audited; remove it if the final root dependency closure does not consume it.

## IntrinsicGeneratorRecursion.lean

**Retained:** `pairBlock_outer`, `pairBlock_covariance`, `tangentGenerator_covariance`.

**Removed:** `accumulated_full_kernel_return`, `flow_add`, `flow_commutes_generator`, `pairGenerator`, `pairStep`, `pairStep_add`, `pairStep_generator`, `pairStep_inverse`, `pairStep_iterate`, `pairStep_kernel`, `pairStep_zero`, `recursive_full_kernel_return`, `recursive_generator`, `recursive_kernel`, `tangentGenerator_eq_of_commuting_unitary`.


## ActualSuccessorCovariance.lean

**Retained:** `unitary_normSq`, `companion_unitary_covariance`, `sharedReturn_covariance`, `transportState`, `state_ext`, `sectionTransport_comp`, `transportState_admitted`, `glued_successor_covariance`.

**Removed:** `actual_phase_obstruction_inputs`, `coordinateAnchor_zero`, `glued_action_covariance`, `glued_iterate_covariance`, `producedAfter_covariant`, `producedAfter_weighted_phase_covariant`, `transportState_phaseSeed`.

`IntrinsicGeneratorRecursion` now imports `CommutatorSelection` and the direct Mathlib conjugate-transpose API; no exponential/flow implementation remains. `ActualSuccessorCovariance` imports `IntrinsicPhaseSuccessor`, `PhaseResponseSelection` (for `unitary_det_norm`), and the trimmed pair covariance module. Unrelated recursive phase-witness and obstruction extensions were removed. Every retained declaration block again matches the original source verbatim.

## PhaseResponseSelection.lean

**Retained:** `unitary_det_norm`.

**Removed:** `PhaseCovariant`, `dimension_two_of_nonconstant_phase`, `exists_phase_transport_fixing_anchor`, `phase_difference_fixed`, `phase_difference_transverse`, `phase_independent_of_two_lt`, `phase_longitudinal_eq`.


## IntrinsicPhaseSuccessor.lean

**Retained:** `gluedStep`, `gluedKernel`, `GluedAdmitted`, `own_sector`, `glued_generator`, `glued_step_admitted`, `gluedProposal`, `glued_action_eq_fixed`, `glued_actual_successor`, `gluedDomain`, `glued_branch`, `own_direction`, `phaseCurve`, `phase_successor_direction`, `phase_successor_direction_derivative`, `phase_successor_direction_nonzero`.

**Removed:** `asPacket`, `asPacket_successor`, `axisCandidate`, `axisCandidate_asPacket`, `axisCandidate_content`, `axisCandidate_successor_content`, `axis_labels_in_ball`, `coordinate_return`, `glued_orbit_eq_fixed`, `glued_step_eq_fixed`, `phase_curve_admitted`, `phase_curve_zero`, `phase_successor_direction_transverse`, `sectionCandidate`, `sectionCandidate_actual_output`, `sectionCandidate_admitted`, `sectionCandidate_phase_derivative`, `sectionCandidate_successor_content`, `sectionCandidate_successor_direction`.

`PhaseResponseSelection` now imports only direct Mathlib dependencies for its determinant-norm proof. `IntrinsicPhaseSuccessor` no longer imports `SymmetricCandidateStates`; it retains the actual glued action/domain/branch and the phase-derivative proof required by the compact recursive certificate. The removed specialized packet and phase-witness branches are not paper-root dependencies. All retained source declaration blocks were checked verbatim against the original tree.

## Compiled-dependency follow-up

The root's compiled dependency list confirmed that the retained paper roots do
not consume `QuadraticCommutatorSelection.dimension_le_two` or its
`dimension_two` wrapper. Both were removed. The dimension necessity still uses
the unchanged `ReturnConstructionConnections.dimension_two_of_positive_commutator`,
which consumes the retained trace-balanced `CommutatorSelection.dimension_le_two`.
`ActualGeneratedCarrier` now imports `QuadraticCommutatorSelection` explicitly.

The graph also confirmed that `ActualSuccessorCovariance.transportState_admitted`
is outside the final root closure. It was removed, together with its
`PhaseResponseSelection` import. The determinant-norm module therefore becomes
unreachable and can be pruned by the root's closure pass. Private helper lemmas
used in retained proof scripts remain even when their names disappear from
compiled proof terms through elaboration or unfolding.

## Final source-command pruning from full compiled graph

- `SuccessiveReturnEvaluation`: removed unused `actual_successor_frame`, `actual_two_full_carrier`, and `actual_two_kernel_formula`. Retained the complete helper chain for `actual_two_content` and `actual_four_successors`; all retained declaration statements/proofs are unchanged. The sole `GlobalReturnSuccessor` import remains required.
- `RealHomogeneousPowerObstruction`: removed the unused two-coordinate `no_reproducing_measure` wrapper. Retained the ambient obstruction and all polynomial, moment, integration, and coordinate-probe helpers used by its source proofs. Mathlib imports unchanged.
- `RealHomogeneousPowerReturn`: removed the unused `no_branch` wrapper. Retained the literal proposal, `no_transition`, `admitted_empty`, and dimension/degree endpoint, with both imports unchanged.
- `ConstructedCandidateExclusion`: all seven existing declarations occur in the required compiled dependency graph; no further declaration or import removal was justified.

No build was run by this agent. All changes are confined to the reduced source copy.
