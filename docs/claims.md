# Claim And Dependency Table

Source PDF: `../source/No_Free_Parameters-19.pdf`

This is the first working table. The immediate goal is to make the paper's
proof graph explicit while progressively replacing local assumptions with
imported companion-paper outputs and structured FPL data.

| ID | Paper Statement | Informal Role | Likely Lean Target | Status |
| --- | --- | --- | --- | --- |
| 1 | Primitive law `T_K(Σ) = (K, Σ')` with `K ⊊ Σ'` | Starting axiom/requirement | `ExactClosedState`, `ExactClosedState.stateClosure`, `ExactClosedState.stateClosure_inputState_eq_kernel_closedState`, `ExactClosedState.stateClosure_inputState_eq_kernel_closedState_and_kernelSubstate_ssubset`, `ExactClosedState.stateClosure_inputState_eq_kernel_closedState_and_has_extra_state`, `ExactClosedState.closureOutput`, `ExactClosedState.closureOutput_eq_kernel_closedState`, `ExactClosedState.closureOutput_eq_kernel_closedState_and_kernelSubstate_ssubset`, `ExactClosedState.closureOutput_eq_kernel_closedState_and_has_extra_state`, `ExactClosedState.toExactFixedPoint`, `ExactClosedState.toNonProjectiveExact`, `ExactFixedPoint.stateClosure_inputState_eq_kernel_closedState`, `ExactFixedPoint.stateClosure_inputState_eq_kernel_closedState_and_kernel_properSubstate`, `ExactFixedPoint.stateClosure_inputState_eq_kernel_closedState_and_closedState_has_extra_state`, `ExactFixedPoint.closure_output_eq_kernel_closedState`, `ExactFixedPoint.closure_output_eq_kernel_closedState_and_kernel_properSubstate`, `ExactFixedPoint.closure_output_eq_kernel_closedState_and_closedState_has_extra_state`, `NonProjectiveExact.stateClosure_inputState_eq_kernel_closedState_and_kernel_properSubstate`, `NonProjectiveExact.stateClosure_inputState_eq_kernel_closedState_and_closedState_has_extra_state`, `NonProjectiveExact.closure_output_eq_kernel_closedState_and_kernel_properSubstate`, `NonProjectiveExact.closure_output_eq_kernel_closedState_and_closedState_has_extra_state`, `UnifiedExactNormalizationData.stateClosure_inputState_eq_kernel_closedState`, `UnifiedExactNormalizationData.stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate`, `UnifiedExactNormalizationData.stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState`, `UnifiedExactNormalizationData.closureOutput_eq_kernel_closedState_and_kernelProperSubstate`, `UnifiedExactNormalizationData.closureOutput_eq_kernel_closedState_and_closedStateHasExtraState`, `UnifiedExactNormalization.stateClosure_inputState_eq_kernel_closedState`, `UnifiedExactNormalization.stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate`, `UnifiedExactNormalization.stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState`, `UnifiedExactNormalization.closureOutput_eq_kernel_closedState_and_kernelProperSubstate`, `UnifiedExactNormalization.closureOutput_eq_kernel_closedState_and_closedStateHasExtraState`, `SelectionHypotheses.stateClosure_inputState_eq_kernel_closedState`, `SelectionHypotheses.stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate`, `SelectionHypotheses.stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState`, `SelectionHypotheses.closureOutput_eq_kernel_closedState_and_kernelProperSubstate`, `SelectionHypotheses.closureOutput_eq_kernel_closedState_and_closedStateHasExtraState`, `SelectionFromLadderData.stateClosure_inputState_eq_kernel_closedState`, `SelectionFromLadderData.stateClosure_inputState_eq_kernel_closedState_and_kernelProperSubstate`, `SelectionFromLadderData.stateClosure_inputState_eq_kernel_closedState_and_closedStateHasExtraState`, `SelectionFromLadderData.closureOutput_eq_kernel_closedState_and_kernelProperSubstate`, `SelectionFromLadderData.closureOutput_eq_kernel_closedState_and_closedStateHasExtraState`, `ExactClosedState.kernelSubstate_ssubset_closedState`, `ExactClosedState.kernelSubstate_ne_closedState`, `ExactFixedPoint.closure_kernel_component_eq`, `ExactFixedPoint.kernel_properSubstate`, `ExactFixedPoint.kernel_does_not_exhaust_closedState` | primitive closed-state carrier package plus named state-transform value `T_K(Σ)`, direct same-witness state-transform/strict-containment theorem threaded through unified normalization, selection hypotheses, and final ladder data, reusable pair-output, preservation, strict-subset, same-witness pair/containment/extra-state theorem, and non-exhaustion accessors threaded through the final FPL packages |
| 1.1 | Remark: interpretation of exact solution | Expository guardrail | `ExactClosedState`, `ExactFixedPoint`, `SelectionFromLadderData.stateClosure_inputState_eq_kernel_closedState`, `SelectionFromLadderData.closureOutput_eq_kernel_closedState`, `SelectionFromLadderData.closureOutput_eq_kernel_closedState_and_kernelProperSubstate`, `SelectionFromLadderData.kernelDoesNotExhaustClosedState` docstrings/accessors | documented and exported: exact means the kernel is preserved inside a richer closed state, with the same witness carrying `(K, Σ')` and `K ⊊ Σ'`, not that the closed state is exhausted by the kernel or a projective scalar |
| 2.1 | Lemma: holomorphicity implies phase/contrast compatibility | Analytic/geometric structure | `HolomorphicNormalizedOverlapData`, `HolomorphicNormalizedOverlapData.holomorphicCertificateData`, `HolomorphicNormalizedOverlapData.storedHolomorphicCertificate`, `KernelNormalizedOverlapData.toHolomorphicNormalizedOverlapData`, `KernelNormalizedOverlapData.toHolomorphicNormalizedOverlapData_holomorphic`, `KernelNormalizedOverlapData.toHolomorphicNormalizedOverlapData_storedHolomorphicCertificate`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_normalizedOverlap`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_holomorphicOverlap`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_holomorphicOverlap_normalizedOverlap`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_phase`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_contrast`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_contrastProfile`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_normalizedOverlap_eq_phaseContrast`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_holomorphic`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_storedHolomorphicCertificate`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_holomorphicOverlap_storedHolomorphicCertificate`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_compatible`, `KernelNormalizedOverlapData.toPhaseContrastOverlapData_stored_compatible`, `KernelPhaseContrastOverlapData`, `KernelPhaseContrastOverlapData.toPhaseContrastOverlapData`, `KernelPhaseContrastOverlapData.normalizedOverlap_eq_phaseContrast`, `KernelPhaseContrastOverlapData.phaseContrastCompatible`, `KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall`, `KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall_phase`, `KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall_contrast`, `KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall_contrastProfile`, `KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall_holomorphic`, `KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall_storedHolomorphicCertificate`, `KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_eq_phaseContrast`, `KernelPhaseContrastOverlapData.ofClosedFormEuclideanBall_phaseContrastCompatible`, `PhaseContrastOverlapData.holomorphicOverlap_normalizedOverlap`, `PhaseContrastOverlapData.holomorphicCertificateData`, `PhaseContrastOverlapData.storedHolomorphicCertificate`, `PhaseContrastOverlapData.normalizedOverlap_eq_phaseContrast`, `PhaseContrastOverlapData.holomorphicity_phase_contrast_compatibility`, `PhaseContrastOverlapData.stored_phase_contrast_compatibility` | structured overlap theorem from a reusable holomorphicity certificate, with kernel-normalized overlap conversion constructors and a single data package retaining the denominator, concrete certificate, phase, contrast, profile, and rewrite; the stored intermediate holomorphic-overlap object, closed-form constructor accessors, and stored-certificate compatibility route need no separate wrapper argument |
| 2.3 | Proposition: exact normalized coincidence is diagonal | Normalized overlap sanity check | `BalancedKernelNormalizedOverlapData`, `balancedKernelNormalizedOverlapData`, `BalancedKernelNormalizedCoincidenceData`, `balancedKernelNormalizedCoincidenceData`, `ClosedFormEuclideanBalancedNormalizedCoincidenceData`, `closedFormEuclideanBalancedNormalizedCoincidenceData`, `KernelNormalizedOverlapData`, `KernelNormalizedOverlapData.normalizedOverlap`, `KernelNormalizedOverlapData.normalizedOverlap_diag_eq_one`, `KernelNormalizedOverlapData.ofClosedFormEuclideanBall`, `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_denominator`, `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_eq`, `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_eq_modelKernel_div`, `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_eq_powerLawRatio`, `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_diag_eq_one`, `KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall`, `KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_overlap`, `KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_diagonal_value`, `KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_normalizedOverlap_eq`, `KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_normalizedOverlap_eq_modelKernel_div`, `KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_normalizedOverlap_eq_powerLawRatio`, `KernelNormalizedCoincidenceData.toExactNormalizedCoincidenceData`, `KernelNormalizedCoincidenceData.toExactNormalizedCoincidenceData_normalizedOverlap`, `KernelNormalizedCoincidenceData.toExactNormalizedCoincidenceData_diagonalValue`, `KernelNormalizedCoincidenceData.exact_normalized_coincidence_is_diagonal`, `ClosedFormEuclideanNormalizedCoincidenceData`, `closedFormEuclideanNormalizedCoincidenceData`, `closedFormEuclideanNormalizedCoincidenceData_closedForm`, `closedFormEuclideanNormalizedCoincidenceData_exact_coincidence`, `closedFormEuclideanNormalizedCoincidenceData_overlap`, `closedFormEuclideanNormalizedCoincidenceData_toKernelNormalizedCoincidenceData`, `closedFormEuclideanNormalizedCoincidenceData_normalizedOverlap_eq`, `closedFormEuclideanNormalizedCoincidenceData_normalizedOverlap_eq_modelKernel_div`, `closedFormEuclideanNormalizedCoincidenceData_normalizedOverlap_eq_powerLawRatio`, `closedFormEuclideanNormalizedCoincidenceData_diagonal_value`, `closedFormEuclideanNormalizedCoincidenceData_exact_normalized_coincidence_is_diagonal`, `ClosedFormEuclideanNormalizedCoincidenceData.toKernelNormalizedCoincidenceData`, `ClosedFormEuclideanNormalizedCoincidenceData.toExactNormalizedCoincidenceData`, `ClosedFormEuclideanNormalizedCoincidenceData.exact_normalized_coincidence_is_diagonal`, `ExactNormalizedCoincidenceData.exact_normalized_coincidence_is_diagonal`, `ExactNormalizedCoincidenceData.diagonal_coincidence` | structured overlap theorem with diagonal value proved from a nonzero denominator package; balanced exact-coincidence packages now carry the two-sided denominator route separately from the left-diagonal closed-form guardrail, while Euclidean closed-form data still supplies concrete model/power-law ratio rewrites and named data constructors retaining the supplied exact-coincidence criterion |
| 2.4 | Corollary to diagonal coincidence | Derived overlap property | `KernelNormalizedCoincidenceData.diagonal_value`, `KernelNormalizedCoincidenceData.normalized_coincidence_iff_diagonal`, `KernelNormalizedCoincidenceData.offDiagonal_ne_one`, `KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_normalized_coincidence_iff_diagonal`, `KernelNormalizedCoincidenceData.ofClosedFormEuclideanBall_offDiagonal_ne_one`, `ClosedFormEuclideanNormalizedCoincidenceData.diagonal_value`, `ClosedFormEuclideanNormalizedCoincidenceData.normalized_coincidence_iff_diagonal`, `ClosedFormEuclideanNormalizedCoincidenceData.offDiagonal_ne_one`, `closedFormEuclideanNormalizedCoincidenceData_normalized_coincidence_iff_diagonal`, `closedFormEuclideanNormalizedCoincidenceData_offDiagonal_ne_one`, `ExactNormalizedCoincidenceData.normalized_coincidence_iff_diagonal` | structured overlap theorem, with the normalized diagonal value and off-diagonal exclusion available from kernel-normalized and named closed-form Euclidean data |
| 2.5 | Theorem: Euler cancellation on realized branch | Compatibility pressure | `EulerCancellationData.ofPhaseContrastOverlap`, `EulerCancellationData.ofPhaseContrastOverlap_vanishesOnRealizedBranch`, `EulerCancellationData.ofKernelPhaseContrastOverlapData`, `EulerCancellationData.ofKernelPhaseContrastOverlapData_normalizedOverlap`, `EulerCancellationData.ofKernelPhaseContrastOverlapData_phaseContrastCompatible`, `EulerCancellationData.ofKernelPhaseContrastOverlapData_vanishesOnRealizedBranch`, `EulerCancellationData.ofKernelNormalizedOverlap`, `EulerCancellationData.ofKernelNormalizedOverlap_normalizedOverlap`, `EulerCancellationData.ofKernelNormalizedOverlap_phaseContrastCompatible`, `EulerCancellationData.ofKernelNormalizedOverlap_vanishesOnRealizedBranch`, `EulerCancellationData.ofClosedFormEuclideanBall`, `EulerCancellationData.ofClosedFormEuclideanBall_overlapData`, `EulerCancellationData.ofClosedFormEuclideanBall_normalizedOverlap`, `EulerCancellationData.ofClosedFormEuclideanBall_normalizedOverlap_diag_eq_one`, `EulerCancellationData.ofClosedFormEuclideanBall_phaseContrastCompatible`, `EulerCancellationData.ofClosedFormEuclideanBall_vanishesOnRealizedBranch`, `EulerCancellationData.holomorphic`, `EulerCancellationData.storedHolomorphicCertificate`, `EulerCancellationData.phaseContrastCompatible`, `EulerCancellationData.euler_cancellation_from_phaseContrastCompatible`, `EulerCancellationData.euler_cancellation`, `EulerCancellationData.vanishesOnRealizedBranch`, `EulerCancellationData.eulerDefect_eq_overlap_sub_phaseContrast_on_branch`, `EulerCancellationData.eulerDefect_eq_zero`, `EulerCancellationData.normalizedOverlap_eq_phaseContrast` | structured cancellation theorem from phase/contrast compatibility, with constructors from phase/contrast data, a packaged kernel phase/contrast overlap, kernel-normalized overlap, and closed-form Euclidean overlap plus certificate; the paper-facing theorem now routes through the stored compatibility proof directly, with constructor-level vanishing facts, pointwise cancellation, and rewrite forms exposed |
| 3 | Realized hyperbolic class | Class definition/selection target | `HyperbolicBergmanClass`, `HyperbolicBergmanClass.boundaryPowerLawModel`, `HyperbolicBergmanClass.boundaryKernel_eq_powerLaw`, `HyperbolicBergmanClass.boundaryDeformationConstant`, `HyperbolicBergmanClass.rejectsHolomorphicBoundaryDeformation`, `HyperbolicBergmanClass.localScalarRigidity`, `HyperbolicBergmanClass.rejectsConstantFirstVariation`, `HyperbolicBergmanClassData`, `HyperbolicBergmanClassData.toHyperbolicBergmanClass`, `HyperbolicBergmanClassData.boundaryPowerLaw`, `HyperbolicBergmanClassData.boundaryKernel_eq_powerLaw`, `HyperbolicBergmanClassData.boundaryDeformationConstant`, `HyperbolicBergmanClassData.localScalarRigidity_holds`, `GlobalCH2IdentificationData.boundaryPowerLawModel`, `GlobalCH2IdentificationData.boundaryKernel_eq_powerLaw`, `GlobalCH2IdentificationData.rejectsHolomorphicBoundaryDeformation`, `GlobalCH2IdentificationData.localScalarRigidity`, `CanonicalCH2NormalizationData.boundaryPowerLawModel`, `CanonicalCH2NormalizationData.boundaryKernel_eq_powerLaw`, `CanonicalCH2NormalizationData.rejectsHolomorphicBoundaryDeformation`, `CanonicalCH2NormalizationData.localScalarRigidity`, `hyperbolic_bergman_class_of_companions`, `hyperbolic_bergman_class_data_of_companions`, `hyperbolic_bergman_class_data_of_boundary_rigidity`, `hyperbolic_bergman_class_data_of_boundary_rigidity_boundaryPowerLawModel`, `selection_hypotheses_of_companions`, `selection_hypotheses_of_hyperbolicBergmanData`, `selection_hypotheses_of_boundary_rigidity` | companion-backed class: BSO power-law model/deformation rigidity + SOR local rigidity rejection accessors, retained through global and canonical `CH²` identification layers; final selection hypotheses can now be assembled directly from companion outputs, while the data route keeps the concrete BSO-selected boundary model and projects to the class via BSO's model-to-class theorem instead of hiding it behind `Classical.choice` |
| 4.1 | Proposition: integral defining `T K_n(z,w)` diverges | Analytic obstruction | `ScalarObstructionIntegralData.integral_defining_TK_diverges`, `scalarObstructionIntegralDataOfSingularPowerCutoff_asymptotic`, `scalarObstructionIntegralDataOfSingularPowerCutoff_normalizedCoefficient`, `scalarObstructionIntegralDataOfSingularPowerCutoff_integral_defining_TK_diverges` | structured bridge theorem from SOR boundary-layer asymptotic, with the one-dimensional singular cutoff constructor exposing the retained SOR package and direct FPL divergence theorem |
| 4.2 | Proposition: asymptotic scalar divergence computation | Residue computation | `ScalarObstructionIntegralData.asymptotic_scalar_divergence`, `scalarObstructionIntegralDataOfSingularPowerCutoff_asymptotic_scalar_divergence` | proved normalized limit from SOR, with the singular cutoff route exposed directly |
| 4.3 | Corollary: residue | Scalar residue extraction | `ScalarObstructionIntegralData.scalar_residue_ne_zero`, `scalarObstructionIntegralDataOfSingularPowerCutoff_residue`, `scalarObstructionIntegralDataOfSingularPowerCutoff_residue_ne_zero` | proved nonzero residue from SOR and exposed on the singular cutoff constructor |
| 5.1 | Proposition: boundary/contact integral identity | Contact-volume channel | `StandardContactVolumeData`, `BoundaryLayerContactResidueData`, `BoundaryLayerContactResidueData.contactVolume_coefficient`, `ContactResidueData.boundaryLayerContactResidueData`, `ContactResidueData.boundary_contact_integral_identity`, `ContactResidueData.contactVolume_standardContactVolume`, `ContactResidueData.contactResidue_coefficient_eq_boundaryResidue` | structured bridge theorem from the BSO-owned scalar boundary-layer contact-residue package with selected standard-volume data exposed |
| 5.2 | Theorem: residue as boundary contact volume | Geometric meaning of scalar residue | `BoundaryLayerContactResidueData.contactVolume_isStandard`, `BoundaryLayerContactResidueData.contactResidue_isScalar`, `BoundaryLayerContactResidueData.contactResidue_isStandard`, `BoundaryLayerContactResidueData.contactResidue_noNonRadialWitness`, `BoundaryLayerContactResidueData.contactResidue_coefficient_ne_zero`, `ContactResidueData.contactVolume_isStandard`, `ContactResidueData.residue_as_boundary_contact_volume`, `ContactResidueData.contactResidue_standardContactVolume`, `ContactResidueData.contactResidue_noNonRadialWitness`, `ContactResidueData.contactResidue_coefficient_ne_zero`, `SelectionFromLadderData.contactResidue_scalar`, `SelectionFromLadderData.contactResidue_noNonRadialWitness`, `SelectionFromLadderData.contactResidue_standardContactVolume`, `SelectionFromLadderData.contactResidue_coefficient_ne_zero` | structured contact-volume theorem from a companion-owned boundary-layer contact-residue package; produced scalar contact residue rules out non-radial angular witnesses and is re-exposed in the ladder namespace |
| 6.1 | Proposition: contrast-ball form for K_n on B_n | Intrinsic radial rewrite | `intrinsicRadius`, `IntrinsicRadialForm.kernel_eq_ball_model`, `IntrinsicRadialForm.toContrastBallForm`, `ContrastBallForm.form`, `ContrastBallForm.dimension`, `ContrastBallForm.identify`, `ContrastBallForm.ballForm`, `ContrastBallForm.kernel_eq_ball_model`, `ContrastBallForm.kernel_eq_profile`, `contrast_ball_form`, `ComplexContrastBallKernelForm`, `ComplexIntrinsicRadialForm`, `ComplexIntrinsicRadialForm.toComplexContrastBallForm`, `ComplexContrastBallForm`, `euclideanBergmanPowerLawComplexContrastBallForm`, `complexIntrinsicRadialForm_of_closedFormEuclideanBall`, `complex_contrast_ball_form_of_closedFormEuclideanBall`, `closedFormEuclideanBall_kernel_eq_complexContrastProfile`, `DiagonalRadialBallKernelForm`, `DiagonalIntrinsicRadialForm`, `DiagonalIntrinsicRadialForm.toDiagonalRadialForm`, `DiagonalRadialForm`, `euclideanBergmanPowerLawDiagonalRadialBallForm`, `diagonalIntrinsicRadialForm_of_closedFormEuclideanBall`, `diagonal_radial_form_of_closedFormEuclideanBall`, `closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile`, `ClosedFormEuclideanIntrinsicRadialData`, `closedFormEuclideanIntrinsicRadialData`, `ClosedFormEuclideanIntrinsicRadialData.complexContrastBallForm`, `ClosedFormEuclideanIntrinsicRadialData.diagonalRadialForm`, `ClosedFormEuclideanIntrinsicRadialData.complexForm_kernel_eq_profile`, `ClosedFormEuclideanIntrinsicRadialData.diagonalForm_kernel_diag_eq_profile`, `ClosedFormEuclideanIntrinsicRadialData.kernel_eq_complexContrastProfile`, `ClosedFormEuclideanIntrinsicRadialData.kernel_diag_eq_intrinsicRadiusProfile`, `selection_from_closedFormEuclideanBall_kernel_eq_complexContrastProfile`, `selection_from_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile`, `selection_from_boundary_rigidity_closedFormEuclideanBall_kernel_eq_complexContrastProfile`, `selection_from_boundary_rigidity_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile`, `selection_from_exterior_absorption_closedFormEuclideanBall_kernel_eq_complexContrastProfile`, `selection_from_exterior_absorption_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile`, `selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_kernel_eq_complexContrastProfile`, `selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadiusProfile`, `IntrinsicRadialDivergence.contrastBallForm` | structured theorem from explicit Euclidean intrinsic radial data with selected ball model, identification, radius, kernel rewrites, named data-to-proposition projections for all Section 6 radial forms, a closed-form Euclidean off-diagonal Hermitian-contrast route retained as data through Section 6, and a diagonal intrinsic-radius profile route from the same closed form retained through those constructors |
| 6.2 | Corollary: scalar divergence in intrinsic radius | Intrinsic obstruction | `IntrinsicRadialDivergence.residualScalar`, `IntrinsicRadialDivergence.residualScalar_ne_one`, `IntrinsicRadialDivergence.boundaryResidue_ne_zero`, `IntrinsicRadialDivergence.residualScalarClosureData`, `IntrinsicRadialDivergence.residualScalarClosureData_scalar`, `IntrinsicRadialDivergence.residualScalarClosureData_closure_eq`, `IntrinsicRadialDivergence.contradictsUnifiedExactNormalization`, `IntrinsicRadialDivergence.contradictsUnifiedExactNormalizationData`, `IntrinsicRadialDivergence.contradictsSelectionHypotheses`, `IntrinsicRadialDivergence.contradictsSelectionHypothesesData`, `SelectionHypothesesData.rejectsResidualScalarClosure`, `SelectionHypothesesData.rejectsResidualScalarClosureData`, `SelectionFromLadderData.rejectsIntrinsicRadialDivergence`, `scalar_divergence_in_intrinsic_radius` | structured bridge from Section 4 residue to explicit residual scalar closure data, exact-normalization exclusion, concrete selection-hypothesis data rejection, and final ladder rejection |
| 7.1 | Theorem: residual scalar obstruction | Projective closure exclusion | `residual_scalar_obstruction`, `ScalarOnlyObstruction.boundaryResidue_scalar`, `ScalarOnlyObstruction.noNonRadialBoundaryResidue`, `ScalarOnlyObstruction.deformationConstant_of_factorization` | logical projective-closure theorem proved; scalar-only boundary obstruction now exposes companion-backed residue and deformation-constant bridge lemmas |
| 7.2 | Corollary: exactness exclusion | Rules out scalar freedom | `exactness_exclusion`, `UnifiedExactNormalizationData.rejectsResidualScalarClosure`, `UnifiedExactNormalization.rejectsResidualScalarClosureData`, `SelectionHypotheses.rejectsResidualScalarClosure`, `SelectionHypotheses.rejectsResidualScalarClosureData` | logical theorem proved and exposed through unified-normalization data and the top-level selection-hypothesis package |
| 8.1 | Theorem: unified exact normalization | Collapses normalization channels | `UnifiedExactNormalizationData`, `UnifiedExactNormalizationData.toUnifiedExactNormalization`, `UnifiedExactNormalizationData.toReproductionChannelUnique`, `UnifiedExactNormalizationData.toSingleNormalizationChannel`, `UnifiedExactNormalizationData.selectedChannel`, `UnifiedExactNormalizationData.allChannels_eq_selected`, `UnifiedExactNormalizationData.scalarOnlyObstruction`, `UnifiedExactNormalizationData.boundaryResidue_scalar`, `UnifiedExactNormalizationData.noNonRadialBoundaryResidue`, `UnifiedExactNormalizationData.deformationConstant_of_factorization`, `UnifiedExactNormalizationData.rejectsHolomorphicNonconstantDeformation`, `UnifiedExactNormalization.selectedChannel`, `UnifiedExactNormalization.allChannels_eq_selected`, `UnifiedExactNormalization.singleNormalizationChannel`, `UnifiedExactNormalization.boundaryResidue_scalar`, `UnifiedExactNormalization.noNonRadialBoundaryResidue`, `UnifiedExactNormalization.deformationConstant_of_factorization`, `UnifiedExactNormalization.rejectsHolomorphicNonconstantDeformation`, `unified_exact_normalization_data`, `unified_exact_normalization_data_selection`, `unified_exact_normalization_data_selectedChannel`, `unified_exact_normalization_data_allChannels_eq_selected`, `unified_exact_normalization_data_selectedChannel_exact`, `unified_exact_normalization`, `ScalarOnlyObstruction.rejectsHolomorphicNonconstantDeformation`, `SelectionHypotheses.toUnifiedExactNormalizationData`, `SelectionHypotheses.toUnifiedExactNormalization` | structured theorem from exactness, scalar-only obstruction, and channel selection; scalar-only residue/factorization consequences are retained directly on unified-normalization data and proposition wrappers, and the data constructor definitionally retains the supplied selected channel and exactness witnesses while projecting directly from the stored channel selection to normalization and channel-uniqueness wrappers |
| 8.2 | Theorem: reproduction-channel uniqueness | Single-channel bridge | `ReproductionChannel.closes_normalizedKernel`, `ChannelSelection.selectedChannel_exact`, `ChannelSelection.toReproductionChannelUnique`, `ChannelSelection.toSingleNormalizationChannel`, `ReproductionChannelUnique.selection`, `ReproductionChannelUnique.selectedChannel`, `ReproductionChannelUnique.allChannels_eq_selected`, `ReproductionChannelUnique.selectedChannel_exact`, `reproduction_channel_uniqueness`, `reproduction_channel_uniqueness_of_selection`, `reproduction_channel_uniqueness_of_selection_selectedChannel_exact`, `reproduction_channel_uniqueness_of_selection_allChannels_eq_selected`, `SingleNormalizationChannel.selection`, `SingleNormalizationChannel.selectedChannel`, `SingleNormalizationChannel.allChannels_eq_selected`, `SingleNormalizationChannel.selectedChannel_exact` | proved bridge, consumed through concrete `ChannelSelection` projections from unified normalization, with a data-carrying route from selected-channel witnesses plus exactness and universal equality accessors exposed at both common and FPL layers |
| 8.4 | Definition: section absorption form | Defines absorber `Ξ_A` | `SectionAbsorptionForm`, `SectionAbsorptionForm.BallModel`, `SectionAbsorptionForm.BoundaryModel`, `SectionAbsorptionForm.absorberChannel_eq_channel`, `SectionAbsorptionForm.boundaryContactDegree_eq_absorberDegree`, `SectionAbsorptionForm.ofBergmanKernel`, `SectionAbsorptionForm.ofBergmanKernel_geometry`, `SectionAbsorptionForm.ofBergmanKernel_potential_eq_log_kernel_diagonal`, `SectionAbsorptionForm.ofHermitianKernel`, `SectionAbsorptionForm.ofHermitianKernel_geometry`, `SectionAbsorptionForm.ofHermitianKernel_potential_eq_log_kernel_diagonal`, `ExteriorAbsorptionData`, `SelectionFromLadderData.exteriorAbsorptionForm`, `SelectionFromLadderData.geometry_eq_exteriorAbsorptionGeometry`, `SelectionFromLadderData.exteriorAbsorptionGeometry_eq` | strengthened into theorem-ready exterior absorption package with Euclidean ball/sphere models, named absorber/channel accessors, and Bergman/Hermitian-kernel geometry constructors retained through the final ladder output |
| 8.5 | Lemma: rank-one exterior nilpotence | Structured exterior-rank package | `rankOneExteriorData`, `rankOneExteriorData_exteriorRank`, `rankOneExteriorData_boundaryContactDegree_eq_exteriorRank`, `rankOneExteriorData_exteriorRank_eq_absorber`, `rankOneExteriorData_exteriorRank_eq_one`, `rank_one_exterior_nilpotence`, `rankOneExteriorData_rank_one_exterior_nilpotence`, `rankOneExteriorData_absorber_exteriorRank_eq_one`, `RankOneExteriorData.boundaryContactDegree_eq_one`, `RankOneExteriorData.absorber_exteriorRank_eq_one`, `SelectionFromLadderData.exteriorAbsorptionRankOneExteriorNilpotent`, `SelectionFromLadderData.exteriorAbsorptionAbsorberExteriorRank_eq_one` | proved from a named `RankOneExteriorData` constructor tied to the absorber exterior rank and boundary contact degree, with constructor projections and rank-one evidence retained on final ladder data |
| 8.6 | Theorem: single-channel exterior absorption | Forces `n - 1 = 1` | `ExteriorAbsorptionData.ofSectionAbsorptionForm`, `ExteriorAbsorptionData.ofBergmanKernel`, `ExteriorAbsorptionData.ofBergmanKernel_potential_eq_log_kernel_diagonal`, `ExteriorAbsorptionData.ofHermitianKernel`, `ExteriorAbsorptionData.ofHermitianKernel_potential_eq_log_kernel_diagonal`, `ExteriorAbsorptionData.contactCompatible_holds`, `ExteriorAbsorptionData.toSingleChannelExteriorAbsorption`, `ExteriorAbsorptionData.toSingleChannelExteriorAbsorption_boundaryContactDegree_eq_one`, `SingleChannelExteriorAbsorptionData`, `SingleChannelExteriorAbsorptionData.selectedChannel`, `SingleChannelExteriorAbsorptionData.selectedChannel_exact`, `SingleChannelExteriorAbsorptionData.toSingleNormalizationChannel`, `SingleChannelExteriorAbsorptionData.toHyperbolicBergmanClass`, `SingleChannelExteriorAbsorptionData.toSingleChannelExteriorAbsorption`, `single_channel_exterior_absorption_data`, `single_channel_exterior_absorption_data_selection`, `single_channel_exterior_absorption_from_selection_data`, `single_channel_exterior_absorption_from_selection`, `ExteriorAbsorptionHypotheses.toExteriorAbsorptionData`, `ExteriorAbsorptionHypotheses.toSingleChannelExteriorAbsorption`, `ExteriorAbsorptionHypotheses.selectedChannel_exact`, `ExteriorAbsorptionHypotheses.complexDimension_eq_two`, `paper_ladder_of_exterior_absorption_hypotheses`, `paper_ladder_of_exterior_absorption_hypotheses_channelSelection`, `paper_ladder_of_exterior_absorption_hypotheses_exteriorAbsorption`, `paper_ladder_of_hermitianKernelExteriorAbsorption`, `paper_ladder_of_hermitianKernelExteriorAbsorption_exteriorAbsorption`, `SelectionFromLadderData.exteriorAbsorption_eq_dataProjection`, `SelectionFromLadderData.exteriorAbsorptionContactCompatible`, `SelectionFromLadderData.exteriorAbsorptionBoundaryContactDegree_eq_one`, `single_channel_exterior_absorption`, `single_channel_exterior_absorption_from_data` | structured theorem from packaged exterior absorption data, with constructors from a section form or Bergman/Hermitian-built section form, a data-carrying route that retains the concrete channel selection and hyperbolic Bergman package, plus compatibility-interface projections for selected channel, absorption relation, dimension forcing, and final ladder retention |
| 9.1 | Theorem: dimension forcing | Deduces complex dimension `n = 2` | `dimension_forcing`, `SingleChannelExteriorAbsorption.complexDimension_eq_two`, `ExteriorAbsorptionData.toSingleChannelExteriorAbsorption_complexDimension`, `ExteriorAbsorptionData.complexDimension_eq_two`, `SelectionFromLadderData.exteriorAbsorptionDataDimension_eq_two` | arithmetic core proved and exposed directly from packaged exterior absorption data and final ladder data |
| 10.1 | Theorem: curvature forcing | Fixes `g* := 2/3 g_K`, `K_hol = -1` | `CurvatureNormalizationData`, `CurvatureNormalizationData.kernel_hermitian`, `CurvatureNormalizationData.curvatureScale_forced`, `CurvatureNormalizationData.holomorphicSectionalCurvature_forced`, `SelectionFromLadderData.globalPowerLaw`, `SelectionFromLadderData.globalKernel_eq_powerLaw`, `SelectionFromLadderData.globalKernel_hermitian`, `curvature_normalization_of_global_powerLaw`, `curvature_normalization_of_globalRadialWeight`, `curvature_normalization_of_globalRadialWeight_globalPowerLaw`, `curvature_normalization_of_taylorPathGlobalBergmanRigidity`, `curvature_normalization_of_taylorPathGlobalBergmanRigidity_globalPowerLaw`, `curvature_normalization_of_closedFormEuclideanBall`, `paper_ladder_of_closedFormEuclideanBall`, `paper_ladder_of_closedFormEuclideanBall_globalPowerLaw`, `paper_ladder_of_globalRadialWeight`, `paper_ladder_of_globalRadialWeight_globalPowerLaw`, `paper_ladder_of_taylorPathGlobalBergmanRigidity`, `paper_ladder_of_taylorPathGlobalBergmanRigidity_globalPowerLaw`, `paper_ladder_of_exterior_absorption_closedFormEuclideanBall`, `paper_ladder_of_exterior_absorption_closedFormEuclideanBall_globalPowerLaw`, `paper_ladder_of_exterior_absorption_globalRadialWeight`, `paper_ladder_of_exterior_absorption_globalRadialWeight_globalPowerLaw`, `paper_ladder_of_exterior_absorption_taylorPathGlobalBergmanRigidity`, `paper_ladder_of_exterior_absorption_taylorPathGlobalBergmanRigidity_globalPowerLaw` | structured from dimension forcing + GBR global power-law, including inherited Hermitian symmetry of the selected kernel, direct radial-weight/Taylor curvature constructors, final-ladder global-kernel accessors, and Euclidean closed-form, radial-weight, and Taylor-path GBR routes into the paper ladder |
| 11.1 | Theorem: forced raw kernel diagonal and metric potential | Computes `K(z,z)` and `g*` in dimension 2 | `ReproductionGeometry.ofBergmanKernel`, `ReproductionGeometry.ofBergmanKernel_potential_eq_bergman`, `ReproductionGeometry.ofBergmanKernel_potential_eq_log_kernel_diagonal`, `ReproductionGeometry.ofHermitianKernel`, `ReproductionGeometry.ofHermitianKernel_potential_eq_log_kernel_diagonal`, `ReproductionGeometry.potential_eq_log_kernel_diagonal`, `global_ch2_identification_ofBergmanKernel`, `global_ch2_identification_ofBergmanKernel_potential_eq_log_kernel_diagonal`, `global_ch2_identification_ofHermitianKernel`, `global_ch2_identification_ofHermitianKernel_potential_eq_log_kernel_diagonal`, `canonical_ch2_normalization_ofBergmanKernel`, `canonical_ch2_normalization_ofBergmanKernel_potential_eq_log_kernel_diagonal`, `canonical_ch2_normalization_ofHermitianKernel`, `canonical_ch2_normalization_ofHermitianKernel_potential_eq_log_kernel_diagonal`, `ClosedFormEuclideanBergmanPowerLawData.modelKernel_diag_eq`, `ClosedFormEuclideanBergmanPowerLawData.modelKernel_diag_eq_intrinsicRadius`, `ClosedFormEuclideanBergmanPowerLawData.kernel_diag_eq_closedForm`, `ClosedFormEuclideanBergmanPowerLawData.kernel_diag_eq_intrinsicRadius`, `CurvatureNormalizationData.kernel_eq_powerLaw`, `GlobalCH2IdentificationData.kernel_hermitian`, `GlobalCH2IdentificationData.curvatureScale_forced`, `GlobalCH2IdentificationData.potential`, `GlobalCH2IdentificationData.potential_eq_bergman`, `GlobalCH2IdentificationData.potential_eq_log_kernel_diagonal`, `CanonicalCH2NormalizationData.potential`, `CanonicalCH2NormalizationData.potential_eq_bergman`, `CanonicalCH2NormalizationData.potential_eq_log_kernel_diagonal`, `SelectionFromLadderData.potential`, `SelectionFromLadderData.potential_eq_bergman`, `SelectionFromLadderData.potential_eq_log_kernel_diagonal`, `SelectionFromLadderData.canonicalPotential_eq_log_kernel_diagonal`, `curvature_normalization_of_closedFormEuclideanBall_kernel_diag_eq`, `curvature_normalization_of_closedFormEuclideanBall_kernel_diag_eq_intrinsicRadius`, `curvature_normalization_of_closedFormEuclideanBall_kernel_diag_ne_zero` | structured kernel equality, Hermitian symmetry, explicit Euclidean closed-form and intrinsic-radius diagonal formulas, Hermitian/Bergman-kernel constructors for the global/canonical logarithmic potential route, retained logarithmic Bergman potential through global, canonical, and ladder outputs, diagonal nonzero, and curvature scale via GBR power-law package |
| 12.1 | Proposition: completeness | Structured global completeness package | `completeGlobalModel`, `completeGlobalModel_pointUniformity`, `completeGlobalModel_completeSpace`, `CompleteGlobalModel`, `CompleteGlobalModel.toGlobalComplete`, `globalCH2TopologyData`, `globalCH2TopologyData_completeModel`, `GlobalCH2TopologyData.toGlobalComplete`, `GlobalCH2TopologyData.complete_holds`, `GlobalCH2TopologyData.completeSpace`, `GlobalCH2IdentificationData.complete`, `GlobalCH2IdentificationData.completeSpace`, `CanonicalCH2NormalizationData.complete`, `CanonicalCH2NormalizationData.completeSpace`, `SelectionFromLadderData.complete`, `SelectionFromLadderData.completeSpace`, `SelectionFromLadderData.canonicalComplete`, `SelectionFromLadderData.canonicalCompleteSpace` | imported from GBR `GlobalCH2TopologyData` as concrete completeness data plus mathlib `CompleteSpace` witness, with named constructors, proposition-wrapper projection, and retention through global, canonical, and ladder outputs |
| 12.2 | Proposition: global normalized domain is unit ball | Structured normalized ball-domain package | `normalizedBallModel`, `normalizedBallModel_pointTopology`, `normalizedBallModel_normalizedBallHomeomorph`, `NormalizedBallModel`, `NormalizedBallModel.toNormalizedDomainIsBall`, `globalCH2TopologyData`, `globalCH2TopologyData_normalizedBallModel`, `GlobalCH2TopologyData.toNormalizedDomainIsBall`, `GlobalCH2TopologyData.normalizedDomainIsBall_holds`, `GlobalCH2TopologyData.normalizedBallHomeomorph`, `GlobalCH2TopologyData.normalizedBallHomeomorph_toFun`, `GlobalCH2TopologyData.normalizedBallMap`, `GlobalCH2TopologyData.normalizedBallInverse`, `GlobalCH2TopologyData.normalizedBall_left_inv`, `GlobalCH2TopologyData.normalizedBall_right_inv`, `GlobalCH2TopologyData.normalizedBallMap_bijective`, `GlobalCH2TopologyData.normalizedBallMap_continuous`, `GlobalCH2TopologyData.normalizedBallInverse_continuous`, `GlobalCH2IdentificationData.normalizedDomainIsBall`, `GlobalCH2IdentificationData.normalizedBallHomeomorph`, `GlobalCH2IdentificationData.normalizedBallHomeomorph_toFun`, `GlobalCH2IdentificationData.normalizedBallMap`, `GlobalCH2IdentificationData.normalizedBallInverse`, `GlobalCH2IdentificationData.normalizedBall_left_inv`, `GlobalCH2IdentificationData.normalizedBall_right_inv`, `GlobalCH2IdentificationData.normalizedBallMap_bijective`, `GlobalCH2IdentificationData.normalizedBallMap_continuous`, `GlobalCH2IdentificationData.normalizedBallInverse_continuous`, `CanonicalCH2NormalizationData.normalizedDomainIsBall`, `CanonicalCH2NormalizationData.normalizedBallHomeomorph`, `CanonicalCH2NormalizationData.normalizedBallHomeomorph_toFun`, `CanonicalCH2NormalizationData.normalizedBallMap_bijective`, `CanonicalCH2NormalizationData.normalizedBallMap_continuous`, `CanonicalCH2NormalizationData.normalizedBallInverse_continuous`, `SelectionFromLadderData.normalizedDomainIsBall`, `SelectionFromLadderData.normalizedBallHomeomorph`, `SelectionFromLadderData.normalizedBallHomeomorph_toFun`, `SelectionFromLadderData.normalizedBallMap_bijective`, `SelectionFromLadderData.normalizedBallMap_continuous`, `SelectionFromLadderData.normalizedBallInverse_continuous`, `SelectionFromLadderData.canonicalNormalizedDomainIsBall`, `SelectionFromLadderData.canonicalNormalizedBallHomeomorph`, `SelectionFromLadderData.canonicalNormalizedBallHomeomorph_toFun`, `SelectionFromLadderData.canonicalNormalizedBallMap`, `SelectionFromLadderData.canonicalNormalizedBallInverse`, `SelectionFromLadderData.canonicalNormalizedBall_left_inv`, `SelectionFromLadderData.canonicalNormalizedBall_right_inv`, `SelectionFromLadderData.canonicalNormalizedBallMap_bijective`, `SelectionFromLadderData.canonicalNormalizedBallMap_continuous`, `SelectionFromLadderData.canonicalNormalizedBallInverse_continuous` | imported from GBR `GlobalCH2TopologyData` as a concrete homeomorphism/inverse-map package to the norm-compatible `ComplexEuclideanOpenUnitBall 2`, with named constructors, proposition-wrapper projection, and the homeomorphism itself retained through global, canonical, and ladder outputs |
| 12.3 | Corollary: simple connectedness | Structured simple-connectedness package | `simplyConnectedGlobalModel`, `simplyConnectedGlobalModel_pointTopology`, `simplyConnectedGlobalModel_simplyConnectedSpace`, `SimplyConnectedGlobalModel`, `SimplyConnectedGlobalModel.toGlobalSimplyConnected`, `globalCH2TopologyData`, `globalCH2TopologyData_simplyConnectedModel`, `GlobalCH2TopologyData.toGlobalSimplyConnected`, `GlobalCH2TopologyData.simplyConnected_holds`, `GlobalCH2TopologyData.simplyConnectedSpace`, `GlobalCH2IdentificationData.simplyConnected`, `GlobalCH2IdentificationData.simplyConnectedSpace`, `CanonicalCH2NormalizationData.simplyConnected`, `CanonicalCH2NormalizationData.simplyConnectedSpace`, `SelectionFromLadderData.simplyConnected`, `SelectionFromLadderData.simplyConnectedSpace`, `SelectionFromLadderData.canonicalSimplyConnected`, `SelectionFromLadderData.canonicalSimplyConnectedSpace` | imported from GBR `GlobalCH2TopologyData` as concrete simple-connectedness data plus mathlib `SimplyConnectedSpace` witness, with named constructors, proposition-wrapper projection, and retention through global, canonical, and ladder outputs |
| 13.1 | Theorem: non-projective reproduction forces `CH^2` | Main theorem | `SelectionHypotheses.boundaryResidue_scalar`, `SelectionHypotheses.noNonRadialBoundaryResidue`, `SelectionHypotheses.deformationConstant_of_factorization`, `SelectionHypotheses.rejectsHolomorphicNonconstantDeformation`, `SelectionHypotheses.boundaryDeformationConstant`, `SelectionHypotheses.rejectsHolomorphicBoundaryDeformation`, `SelectionHypotheses.rejectsConstantFirstVariation`, `SelectionFromLadderData`, `SelectionFromLadderData.scalarOnlyObstruction`, `SelectionFromLadderData.boundaryResidue_scalar`, `SelectionFromLadderData.noNonRadialBoundaryResidue`, `SelectionFromLadderData.contactResidue_scalar`, `SelectionFromLadderData.contactResidue_noNonRadialWitness`, `SelectionFromLadderData.contactResidue_standardContactVolume`, `SelectionFromLadderData.contactResidue_coefficient_ne_zero`, `SelectionFromLadderData.deformationConstant_of_factorization`, `SelectionFromLadderData.rejectsHolomorphicNonconstantDeformation`, `SelectionFromLadderData.hyperbolicBergman`, `SelectionFromLadderData.boundaryPowerLawModel`, `SelectionFromLadderData.boundaryKernel_eq_powerLaw`, `SelectionFromLadderData.boundaryDeformationConstant`, `SelectionFromLadderData.rejectsHolomorphicBoundaryDeformation`, `SelectionFromLadderData.localScalarRigidity`, `SelectionFromLadderData.rejectsConstantFirstVariation`, `SelectionFromLadderData.canonicalBoundaryPowerLawModel`, `SelectionFromLadderData.canonicalBoundaryKernel_eq_powerLaw`, `SelectionFromLadderData.canonicalRejectsHolomorphicBoundaryDeformation`, `SelectionFromLadderData.canonicalLocalScalarRigidity`, `SelectionFromLadderData.canonicalRejectsConstantFirstVariation`, `SelectionFromLadderData.rejectsResidualScalarClosure`, `SelectionFromLadderData.rejectsResidualScalarClosureData`, `SelectionFromLadderData.rejectsIntrinsicRadialDivergence`, `SelectionFromLadderData.selectedChannel`, `SelectionFromLadderData.allChannels_eq_selected`, `SelectionFromLadderData.selectedChannel_exact`, `SelectionFromLadderData.exteriorAbsorptionForm`, `SelectionFromLadderData.exteriorAbsorptionRankOneExteriorNilpotent`, `SelectionFromLadderData.exteriorAbsorptionBoundaryContactDegree_eq_one`, `SelectionFromLadderData.exteriorAbsorptionDimension_eq_two`, `SelectionFromLadderData.exteriorAbsorptionDataDimension_eq_two`, `SelectionFromLadderData.curvatureComplexDimension_eq_two`, `SelectionFromLadderData.curvatureScale_forced`, `SelectionFromLadderData.holomorphicSectionalCurvature_forced`, `SelectionFromLadderData.globalPowerLaw`, `SelectionFromLadderData.globalKernel_eq_powerLaw`, `SelectionFromLadderData.globalKernel_hermitian`, `SelectionFromLadderData.completeSpace`, `SelectionFromLadderData.canonicalCompleteSpace`, `SelectionFromLadderData.simplyConnectedSpace`, `SelectionFromLadderData.canonicalSimplyConnectedSpace`, `SelectionFromLadderData.normalizedBallMap`, `SelectionFromLadderData.normalizedBallInverse`, `SelectionFromLadderData.normalizedBall_left_inv`, `SelectionFromLadderData.normalizedBall_right_inv`, `SelectionFromLadderData.normalizedBallMap_bijective`, `SelectionFromLadderData.normalizedBallMap_continuous`, `SelectionFromLadderData.normalizedBallInverse_continuous`, `SelectionFromLadderData.canonicalNormalizedBallMap`, `SelectionFromLadderData.canonicalNormalizedBallInverse`, `SelectionFromLadderData.canonicalNormalizedBall_left_inv`, `SelectionFromLadderData.canonicalNormalizedBall_right_inv`, `SelectionFromLadderData.canonicalNormalizedBallMap_bijective`, `SelectionFromLadderData.canonicalNormalizedBallMap_continuous`, `SelectionFromLadderData.canonicalNormalizedBallInverse_continuous`, `paper_ladder_of_closedFormEuclideanBall`, `paper_ladder_of_closedFormEuclideanBall_globalPowerLaw`, `paper_ladder_of_exterior_absorption_hypotheses`, `paper_ladder_of_exterior_absorption_closedFormEuclideanBall`, `paper_ladder_of_exterior_absorption_closedFormEuclideanBall_globalPowerLaw`, `selection_hypotheses_of_companions`, `selection_hypotheses_of_boundary_rigidity`, `selection_from_ladder_data`, `selection_from_ladder`, `selection_from_closedFormEuclideanBall_data`, `selection_from_closedFormEuclideanBall`, `selection_from_boundary_rigidity_closedFormEuclideanBall_data`, `selection_from_boundary_rigidity_closedFormEuclideanBall`, `selection_from_exterior_absorption_closedFormEuclideanBall_data`, `selection_from_exterior_absorption_closedFormEuclideanBall`, `selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_data`, `selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall`, `canonical_ch2_normalization`, `CanonicalCH2NormalizationData.kernel_hermitian`, `CanonicalCH2NormalizationData.boundaryPowerLawModel`, `CanonicalCH2NormalizationData.boundaryKernel_eq_powerLaw`, `CanonicalCH2NormalizationData.rejectsHolomorphicBoundaryDeformation`, `CanonicalCH2NormalizationData.localScalarRigidity`, `CanonicalCH2NormalizationData.rejectsConstantFirstVariation`, `CanonicalCH2NormalizationData.potential`, `CanonicalCH2NormalizationData.potential_eq_log_kernel_diagonal`, `CanonicalCH2NormalizationData.completeSpace`, `CanonicalCH2NormalizationData.simplyConnectedSpace`, `CanonicalCH2NormalizationData.normalizedBallMap`, `CanonicalCH2NormalizationData.normalizedBallInverse`, `CanonicalCH2NormalizationData.normalizedBall_left_inv`, `CanonicalCH2NormalizationData.normalizedBall_right_inv` | top-level composition now returns structured canonical data while retaining direct accessors for unified normalization, exact closed-state non-exhaustion, companion-built selection hypotheses, Section 8 exterior-absorption ladder construction, closed-form Euclidean ball ladder construction, direct closed-form final-selection constructors, Section 5 contact residue facts, residual-scalar and intrinsic-radial divergence rejection, selected channel, full Section 8 exterior absorption data, curvature, global power-law kernel equality, Hermitian kernel symmetry, logarithmic potential, global topology, normalized ball homeomorphism, and companion-rigidity rejection witnesses on both final ladder data and the canonical `CH²` theorem object |
| 13.2 | Corollary: four real dimensions | Physical dimension statement | `CanonicalCH2NormalizationData.realDimension_eq_four` | arithmetic corollary proved from complex dimension 2 |

## Companion Claim Tables

- [companions/scalar-obstruction-rigidity.md](companions/scalar-obstruction-rigidity.md) - local perturbative scalar
  obstruction rigidity, likely feeding FPL claims 3, 4.1-4.3, 7.1, and 8.1.
- [companions/boundary-scalar-obstruction-rigidity.md](companions/boundary-scalar-obstruction-rigidity.md) - boundary/contact
  scalar obstruction rigidity, likely feeding FPL claims 5.1-5.2, 7.1, and
  8.1.
- [companions/global-bergman-rigidity.md](companions/global-bergman-rigidity.md) - global radial-weight and Bergman
  rigidity program, likely feeding FPL claims 10.1-13.1.

## Ongoing Audit Targets

1. Keep replacing remaining theorem-ladder inputs with named packages owned by
   the appropriate FPL or companion module.
2. Separate global analytic/topological inputs from formal composition layers so
   upstream candidates are clear.
3. Promote reusable structured inputs into upstream candidates once their
   owning paper layer no longer depends on FPL-specific vocabulary.

## Recent Integration Evidence

- FPL 12.1-12.3 and GBR.7 now expose named global-topology constructors:
  `completeGlobalModel`, `simplyConnectedGlobalModel`,
  `normalizedBallModel`, and `globalCH2TopologyData`, with simp projections
  for the stored completeness, simple-connectedness, normalized-ball, and
  combined topology witnesses.
- Claim 2.3 now has a balanced denominator route:
  `BalancedKernelNormalizedOverlapData`,
  `BalancedKernelNormalizedCoincidenceData`, and
  `ClosedFormEuclideanBalancedNormalizedCoincidenceData` retain a symmetric
  denominator package, diagonal value, off-diagonal exclusion, and the
  closed-form model-kernel rewrite without using the left-diagonal constructor.
- Claim 8.5 now has a named paper-facing constructor,
  `rankOneExteriorData`, with simp projections for the exterior rank,
  boundary-contact/exterior-rank equality, absorber-rank equality, and
  rank-one proof. The direct consequences
  `rankOneExteriorData_rank_one_exterior_nilpotence` and
  `rankOneExteriorData_absorber_exteriorRank_eq_one` expose the nilpotence and
  absorber-rank facts without unpacking the structure fields manually.
- Claim 2.3 now records the obstruction to deriving exact coincidence from the
  lightweight left-diagonal closed-form normalizer:
  `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_center_left`
  proves the center row is identically one, while
  `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_exact_coincidence_forces_center_eq`,
  `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_exact_coincidence_subsingleton`,
  `ClosedFormEuclideanNormalizedCoincidenceData.exact_coincidence_forces_center_eq`,
  and `ClosedFormEuclideanNormalizedCoincidenceData.point_subsingleton` show
  that any exact-coincidence criterion for that left normalizer collapses the
  point carrier. Exact coincidence therefore remains routed through an explicit
  analytic witness or a stronger non-left normalization package.
- FPL Sections 8.6 and 13.1 now retain the data-carrying exterior absorption
  route at the final ladder layer via
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData`,
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_selectedChannel_exact`,
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_formChannel_eq_selectedChannel`,
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_formAbsorberChannel_eq_selectedChannel`,
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_formBoundaryContactDegree_eq_one`,
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_absorberBoundaryContactDegree_eq_one`,
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_toSingleChannelExteriorAbsorption`,
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_toSingleNormalizationChannel`,
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_toHyperbolicBergmanClass`,
  and
  `SelectionFromLadderData.singleChannelExteriorAbsorptionData_complexDimension_eq_two`.
- The Section 8 exterior-absorption package now exposes its channel/form
  compatibility and one-dimensional boundary/contact witnesses directly through
  `SingleChannelExteriorAbsorptionData.form_channel_eq_selectedChannel`,
  `SingleChannelExteriorAbsorptionData.form_absorberChannel_eq_selectedChannel`,
  `SingleChannelExteriorAbsorptionData.formBoundaryContactDegree_eq_one`,
  `SingleChannelExteriorAbsorptionData.absorberBoundaryContactDegree_eq_one`,
  `ExteriorAbsorptionData.formBoundaryContactDegree_eq_one`, and
  `ExteriorAbsorptionData.absorberBoundaryContactDegree_eq_one`, with final
  ladder projections
  `SelectionFromLadderData.exteriorAbsorptionFormChannel_eq_selectedChannel`,
  `SelectionFromLadderData.exteriorAbsorptionAbsorberChannel_eq_selectedChannel`,
  `SelectionFromLadderData.exteriorAbsorptionFormBoundaryContactDegree_eq_one`,
  and
  `SelectionFromLadderData.exteriorAbsorptionAbsorberBoundaryContactDegree_eq_one`.
- `SelectionHypothesesData` now exposes the exact closed-state consequences
  directly, including
  `SelectionHypothesesData.stateClosure_inputState_eq_kernel_closedState`,
  `SelectionHypothesesData.closureOutput_eq_kernel_closedState`,
  `SelectionHypothesesData.closureOutput_eq_kernel_closedState_and_kernelProperSubstate`,
  `SelectionHypothesesData.kernelDoesNotExhaustClosedState`, and
  `SelectionHypothesesData.closureOutput_eq_kernel_closedState_and_closedStateHasExtraState`.
- The common exactness layer now exposes a selected closed-state witness from
  `ExactFixedPoint` through `ExactFixedPoint.data`, retaining same-witness
  state-transform, pair-output, strict-containment, non-exhaustion, and
  extra-state accessors:
  `ExactFixedPoint.data_stateClosure_inputState_eq_kernel_closedState`,
  `ExactFixedPoint.data_closureOutput_eq_kernel_closedState`,
  `ExactFixedPoint.data_kernelSubstate_ssubset_closedState`,
  `ExactFixedPoint.data_kernelSubstate_ne_closedState`,
  `ExactFixedPoint.data_has_extra_state`,
  `ExactFixedPoint.data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate`,
  and
  `ExactFixedPoint.data_closureOutput_eq_kernel_closedState_and_has_extra_state`.
- The non-projective exactness package now reuses that selected witness
  directly through `NonProjectiveExact.data`,
  `NonProjectiveExact.data_stateClosure_inputState_eq_kernel_closedState`,
  `NonProjectiveExact.data_closureOutput_eq_kernel_closedState`,
  `NonProjectiveExact.data_kernelSubstate_ssubset_closedState`,
  `NonProjectiveExact.data_kernelSubstate_ne_closedState`,
  `NonProjectiveExact.data_has_extra_state`,
  `NonProjectiveExact.data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate`,
  and
  `NonProjectiveExact.data_closureOutput_eq_kernel_closedState_and_has_extra_state`.
- Unified normalization and selection hypotheses now retain that same selected
  closed-state witness through
  `UnifiedExactNormalizationData.exactClosedState`,
  `UnifiedExactNormalizationData.exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate`,
  `UnifiedExactNormalization.exactClosedState`,
  `UnifiedExactNormalization.exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate`,
  `SelectionHypotheses.exactClosedState`,
  `SelectionHypotheses.exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate`,
  `SelectionHypothesesData.exactClosedState`, and
  `SelectionHypothesesData.exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate`.
- The final ladder output also exposes this selected closed-state witness via
  `SelectionFromLadderData.exactClosedState`,
  `SelectionFromLadderData.exactClosedState_stateClosure_inputState_eq_kernel_closedState`,
  `SelectionFromLadderData.exactClosedState_closureOutput_eq_kernel_closedState`,
  `SelectionFromLadderData.exactClosedState_kernelSubstate_ssubset_closedState`,
  `SelectionFromLadderData.exactClosedState_kernelSubstate_ne_closedState`,
  `SelectionFromLadderData.exactClosedState_has_extra_state`,
  `SelectionFromLadderData.exactClosedState_closureOutput_eq_kernel_closedState_and_kernelProperSubstate`,
  and
  `SelectionFromLadderData.exactClosedState_closureOutput_eq_kernel_closedState_and_has_extra_state`.
- Data-carrying selection hypotheses now feed Section 8.1 and the final ladder
  without first forgetting to the proposition wrapper via
  `SelectionHypothesesData.toUnifiedExactNormalizationData`,
  `SelectionHypothesesData.toUnifiedExactNormalization`,
  and
  `selection_from_ladder_data_of_hypothesesData_unified`.
- FPL Sections 12.1-12.3 now expose the concrete GBR topology/domain witnesses
  directly through the global, canonical, and final ladder layers, including
  `GlobalCH2IdentificationData.completeModel`,
  `GlobalCH2IdentificationData.simplyConnectedModel`,
  `GlobalCH2IdentificationData.normalizedBallModel`,
  `CanonicalCH2NormalizationData.completeModel`,
  `CanonicalCH2NormalizationData.simplyConnectedModel`,
  `CanonicalCH2NormalizationData.normalizedBallModel`,
  `SelectionFromLadderData.completeModel`,
  `SelectionFromLadderData.simplyConnectedModel`,
  `SelectionFromLadderData.normalizedBallModel`,
  `SelectionFromLadderData.canonicalCompleteModel`,
  `SelectionFromLadderData.canonicalSimplyConnectedModel`, and
  `SelectionFromLadderData.canonicalNormalizedBallModel`.
- FPL Section 6 now exposes the closed-form Euclidean intrinsic-radial witness
  data directly from `ClosedFormEuclideanIntrinsicRadialData`, including
  `ClosedFormEuclideanIntrinsicRadialData.complexForm_dimension`,
  `ClosedFormEuclideanIntrinsicRadialData.diagonalForm_dimension`,
  `ClosedFormEuclideanIntrinsicRadialData.complexForm_contrast_eq`,
  `ClosedFormEuclideanIntrinsicRadialData.complexForm_profile_eq`,
  `ClosedFormEuclideanIntrinsicRadialData.diagonalForm_radius_eq`, and
  `ClosedFormEuclideanIntrinsicRadialData.diagonalForm_profile_eq`.
  The constructor route also exposes the same facts directly through
  `closedFormEuclideanIntrinsicRadialData_complexForm_dimension`,
  `closedFormEuclideanIntrinsicRadialData_diagonalForm_dimension`,
  `closedFormEuclideanIntrinsicRadialData_complexForm_contrast_eq`,
  `closedFormEuclideanIntrinsicRadialData_complexForm_profile_eq`,
  `closedFormEuclideanIntrinsicRadialData_diagonalForm_radius_eq`,
  `closedFormEuclideanIntrinsicRadialData_diagonalForm_profile_eq`,
  `closedFormEuclideanIntrinsicRadialData_kernel_eq_complexContrastProfile`,
  and
  `closedFormEuclideanIntrinsicRadialData_kernel_diag_eq_intrinsicRadiusProfile`.
- FPL Section 13.1 now has direct data-preserving final-selection constructors
  from concrete hyperbolic Bergman data and from the BSO/SOR boundary-rigidity
  route:
  `SelectionHypothesesData`,
  `SelectionHypothesesData.toSelectionHypotheses`,
  `selection_hypotheses_data_of_hyperbolicBergmanData`,
  `selection_hypotheses_data_of_boundary_rigidity`,
  `selection_from_ladder_data_of_hypothesesData`,
  `selection_from_ladder_of_hypothesesData`,
  `selection_from_ladder_data_of_hyperbolicBergmanData`,
  `selection_from_ladder_of_hyperbolicBergmanData`,
  `selection_from_ladder_data_of_boundary_rigidity`, and
  `selection_from_ladder_of_boundary_rigidity`.
- The BSO/SOR boundary-rigidity route can now consume the full SOR monomial
  proof package directly, retaining the route from SOR.2-SOR.7 instead of
  accepting only a proposition-level local-rigidity projection:
  `hyperbolic_bergman_class_data_of_monomialRigidityProofData`,
  `hyperbolic_bergman_class_data_of_boundary_rigidity_monomialRigidityProofData`,
  `selection_hypotheses_data_of_boundary_rigidity_monomialRigidityProofData`,
  `selection_from_ladder_data_of_boundary_rigidity_monomialRigidityProofData`,
  `selection_from_ladder_of_boundary_rigidity_monomialRigidityProofData`,
  `selection_from_boundary_rigidity_closedFormEuclideanBall_data_of_monomialRigidityProofData`,
  `selection_from_boundary_rigidity_closedFormEuclideanBall_of_monomialRigidityProofData`,
  `selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_data_of_monomialRigidityProofData`,
  and
  `selection_from_boundary_rigidity_exterior_absorption_closedFormEuclideanBall_of_monomialRigidityProofData`.
- The SOR monomial proof package now identifies the final positive-mode
  witness family with the earlier linear and higher nonconstancy stages through
  `MonomialRigidityProofData.monomialRigidityData_eq_inputs`,
  `MonomialRigidityProofData.monomialRigidityData_nonconstantData_one`,
  `MonomialRigidityProofData.monomialRigidityData_nonconstantData_higher`,
  `MonomialRigidityProofData.monomialRigidityData_linear_mixedCoefficient`,
  and
  `MonomialRigidityProofData.monomialRigidityData_higher_mixedCoefficient`.
- FPL curvature and final-selection routes can now consume the data-carrying
  GBR proof packages directly:
  `curvature_normalization_of_radialWeightRigidityProofData`,
  `curvature_normalization_of_taylorPathRigidityProofData`,
  `paper_ladder_of_radialWeightRigidityProofData`,
  `paper_ladder_of_taylorPathRigidityProofData`,
  `paper_ladder_of_exterior_absorption_radialWeightRigidityProofData`,
  `paper_ladder_of_exterior_absorption_taylorPathRigidityProofData`,
  `selection_from_radialWeightRigidityProofData_data`,
  `selection_from_radialWeightRigidityProofData`,
  `selection_from_taylorPathRigidityProofData_data`, and
  `selection_from_taylorPathRigidityProofData`,
  with Section 8 exterior-absorption variants
  `selection_from_exterior_absorption_radialWeightRigidityProofData_data`,
  `selection_from_exterior_absorption_radialWeightRigidityProofData`,
  `selection_from_exterior_absorption_taylorPathRigidityProofData_data`, and
  `selection_from_exterior_absorption_taylorPathRigidityProofData`.
- The GBR proof-data constructors now expose their selected global power-law
  packages directly via
  `radial_weight_rigidity_proof_data_globalPowerLaw`,
  `radial_weight_rigidity_proof_data_globalPowerLaw_powerLaw`,
  `radial_weight_rigidity_proof_data_kernel_eq_powerLaw`,
  `radial_weight_rigidity_proof_data_kernel_hermitian`,
  `taylor_path_rigidity_proof_data_globalPowerLaw`,
  `taylor_path_rigidity_proof_data_globalPowerLaw_powerLaw`,
  `taylor_path_rigidity_proof_data_kernel_eq_basePowerLaw`,
  `taylor_path_rigidity_proof_data_correctionAt_eq_zero`, and
  `taylor_path_rigidity_proof_data_kernel_hermitian`.
- The GBR Taylor-path route now exposes the boundary-transfer origin of each
  forced coefficient correction directly through
  `TaylorPathBoundaryTransferData.toTaylorPathForcingData_coefficientCorrectionOfRadialCorrection`,
  `TaylorPathInductionHypotheses.orderJCoefficientCorrection_eq_boundaryTransfer`,
  `TaylorPathInductionHypotheses.orderJCoefficientCorrection_deformationFactor`,
  `TaylorPathRigidityProofData.orderJCoefficientCorrection_eq_boundaryTransfer`,
  and
  `TaylorPathRigidityProofData.orderJCoefficientCorrection_deformationFactor`.
- The FPL final-selection layer now retains the GBR Taylor-path provenance of
  the selected global power-law package through
  `selection_from_ladder_data_globalPowerLaw`,
  `selection_from_ladder_data_of_hypothesesData_globalPowerLaw`,
  `selection_from_globalRadialWeight_data_globalPowerLaw`,
  `selection_from_globalRadialWeight_data_globalPowerLaw_powerLaw`,
  `selection_from_globalRadialWeight_data_kernel_eq_powerLaw`,
  `selection_from_globalRadialWeight_data_kernel_hermitian`,
  `selection_from_radialWeightRigidityProofData_data_globalPowerLaw`,
  `selection_from_radialWeightRigidityProofData_data_globalPowerLaw_powerLaw`,
  `selection_from_radialWeightRigidityProofData_data_kernel_eq_powerLaw`,
  `selection_from_radialWeightRigidityProofData_data_kernel_hermitian`,
  `selection_from_taylorPathGlobalBergmanRigidity_data_globalPowerLaw`,
  `selection_from_taylorPathGlobalBergmanRigidity_data_globalPowerLaw_powerLaw`,
  `selection_from_taylorPathGlobalBergmanRigidity_data_kernel_eq_basePowerLaw`,
  `selection_from_taylorPathGlobalBergmanRigidity_data_kernel_eq_powerLaw`,
  `selection_from_taylorPathGlobalBergmanRigidity_data_kernel_hermitian`,
  `selection_from_taylorPathGlobalBergmanRigidity_data_correctionAt_eq_zero`,
  `selection_from_taylorPathRigidityProofData_data_globalPowerLaw`,
  `selection_from_taylorPathRigidityProofData_data_globalPowerLaw_powerLaw`,
  `selection_from_taylorPathRigidityProofData_data_kernel_eq_basePowerLaw`,
  `selection_from_taylorPathRigidityProofData_data_kernel_eq_powerLaw`,
  `selection_from_taylorPathRigidityProofData_data_kernel_hermitian`,
  `selection_from_taylorPathRigidityProofData_data_correctionAt_eq_zero`,
  `selection_from_exterior_absorption_globalRadialWeight_data_globalPowerLaw`,
  `selection_from_exterior_absorption_globalRadialWeight_data_globalPowerLaw_powerLaw`,
  `selection_from_exterior_absorption_globalRadialWeight_data_kernel_eq_powerLaw`,
  `selection_from_exterior_absorption_globalRadialWeight_data_kernel_hermitian`,
  `selection_from_exterior_absorption_radialWeightRigidityProofData_data_globalPowerLaw`,
  `selection_from_exterior_absorption_radialWeightRigidityProofData_data_globalPowerLaw_powerLaw`,
  `selection_from_exterior_absorption_radialWeightRigidityProofData_data_kernel_eq_powerLaw`,
  `selection_from_exterior_absorption_radialWeightRigidityProofData_data_kernel_hermitian`,
  `selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_globalPowerLaw`,
  `selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_globalPowerLaw_powerLaw`,
  `selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_kernel_eq_basePowerLaw`,
  `selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_kernel_eq_powerLaw`,
  `selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_kernel_hermitian`,
  `selection_from_exterior_absorption_taylorPathGlobalBergmanRigidity_data_correctionAt_eq_zero`,
  `selection_from_exterior_absorption_taylorPathRigidityProofData_data_globalPowerLaw`,
  `selection_from_exterior_absorption_taylorPathRigidityProofData_data_globalPowerLaw_powerLaw`,
  `selection_from_exterior_absorption_taylorPathRigidityProofData_data_kernel_eq_basePowerLaw`,
  `selection_from_exterior_absorption_taylorPathRigidityProofData_data_kernel_eq_powerLaw`,
  `selection_from_exterior_absorption_taylorPathRigidityProofData_data_kernel_hermitian`,
  and
  `selection_from_exterior_absorption_taylorPathRigidityProofData_data_correctionAt_eq_zero`.
- The closed-form Euclidean-ball final-selection routes now expose their GBR
  global power-law packages and concrete kernel consequences through
  `selection_from_closedFormEuclideanBall_data_globalPowerLaw`,
  `selection_from_closedFormEuclideanBall_data_globalPowerLaw_powerLaw`,
  `selection_from_closedFormEuclideanBall_data_kernel_eq_powerLaw`,
  `selection_from_closedFormEuclideanBall_data_kernel_hermitian`,
  `selection_from_closedFormEuclideanBall_data_kernel_diag_ne_zero`,
  `selection_from_exterior_absorption_closedFormEuclideanBall_data_globalPowerLaw`,
  `selection_from_exterior_absorption_closedFormEuclideanBall_data_globalPowerLaw_powerLaw`,
  `selection_from_exterior_absorption_closedFormEuclideanBall_data_kernel_eq_powerLaw`,
  `selection_from_exterior_absorption_closedFormEuclideanBall_data_kernel_hermitian`,
  and
  `selection_from_exterior_absorption_closedFormEuclideanBall_data_kernel_diag_ne_zero`.
- The Euclidean closed-form curvature-normalization route now exposes the same
  GBR-selected package directly through
  `curvature_normalization_of_closedFormEuclideanBall_globalPowerLaw`,
  `curvature_normalization_of_closedFormEuclideanBall_globalPowerLaw_powerLaw`,
  `curvature_normalization_of_closedFormEuclideanBall_kernel_eq_powerLaw`, and
  `curvature_normalization_of_closedFormEuclideanBall_kernel_hermitian`.
- FPL hyperbolic-class, selection-hypothesis, and final-ladder routes can now
  consume the data-carrying BSO proof package directly, including the fully
  packaged BSO/SOR route:
  `hyperbolic_bergman_class_data_of_boundaryRigidityProofData`,
  `hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData`,
  `hyperbolic_bergman_class_data_of_boundaryRigidityProofData_boundaryKernel_eq_powerLaw`,
  `hyperbolic_bergman_class_data_of_boundaryRigidityProofData_localScalarRigidity`,
  `hyperbolic_bergman_class_data_of_boundaryRigidityProofData_rejectsHolomorphicBoundaryDeformation`,
  `hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData_boundaryKernel_eq_powerLaw`,
  `hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData_localScalarRigidity`,
  `hyperbolic_bergman_class_data_of_boundaryRigidityProofData_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation`,
  `selection_hypotheses_data_of_boundaryRigidityProofData`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_boundaryPowerLawModel`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_boundaryKernel_eq_powerLaw`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_rejectsHolomorphicBoundaryDeformation`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_rejectsConstantFirstVariation`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_boundaryPowerLawModel`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_boundaryKernel_eq_powerLaw`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation`,
  `selection_hypotheses_data_of_boundaryRigidityProofData_monomialRigidityProofData_rejectsConstantFirstVariation`,
  `selection_from_ladder_data_of_boundaryRigidityProofData`,
  `selection_from_ladder_data_of_boundaryRigidityProofData_boundaryKernel_eq_powerLaw`,
  `selection_from_ladder_data_of_boundaryRigidityProofData_rejectsHolomorphicBoundaryDeformation`,
  `selection_from_ladder_data_of_boundaryRigidityProofData_rejectsConstantFirstVariation`,
  `selection_from_ladder_data_of_boundaryRigidityProofData_monomialRigidityProofData`,
  `selection_from_ladder_data_of_boundaryRigidityProofData_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation`,
  `selection_from_ladder_of_boundaryRigidityProofData`, and
  `selection_from_ladder_of_boundaryRigidityProofData_monomialRigidityProofData`.
- The closed-form and Section 8 exterior-absorption FPL routes now also accept
  data-carrying BSO proof packages directly, with SOR monomial proof-data
  variants:
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_data`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_boundaryKernel_eq_powerLaw`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_rejectsHolomorphicBoundaryDeformation`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_rejectsConstantFirstVariation_of_localRigidity`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_data_of_monomialRigidityProofData`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_of_monomialRigidityProofData`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_monomialRigidityProofData_boundaryKernel_eq_powerLaw`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation`,
  `selection_from_boundaryRigidityProofData_closedFormEuclideanBall_rejectsConstantFirstVariation`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_data`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_boundaryKernel_eq_powerLaw`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_rejectsHolomorphicBoundaryDeformation`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_rejectsConstantFirstVariation_of_localRigidity`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_data_of_monomialRigidityProofData`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_of_monomialRigidityProofData`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_monomialRigidityProofData_boundaryKernel_eq_powerLaw`,
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_monomialRigidityProofData_rejectsHolomorphicBoundaryDeformation`,
  and
  `selection_from_boundaryRigidityProofData_exterior_absorption_closedFormEuclideanBall_rejectsConstantFirstVariation`.
