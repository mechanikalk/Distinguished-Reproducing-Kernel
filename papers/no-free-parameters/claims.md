# Claim And Dependency Table

Source PDF: `pdf/No_Free_Parameters-19.pdf`

This is the first working table. The immediate goal is to make the paper's
proof graph explicit while progressively replacing local assumptions with
imported companion-paper outputs and structured FPL data.

| ID | Paper Statement | Informal Role | Likely Lean Target | Status |
| --- | --- | --- | --- | --- |
| 1 | Primitive law `T_K(Σ) = (K, Σ')` with `K ⊊ Σ'` | Structured primitive exact-closure package | `exactClosedState`, `ExactClosedState`, `ExactClosedState.stateClosure`, `ExactClosedState.closureOutput`, `ExactClosedState.closureOutput_eq_kernel_closedState`, `ExactClosedState.kernelSubstate_subset_closedState`, `ExactClosedState.kernelSubstate_ssubset_closedState`, `ExactClosedState.kernel_mem_closedState`, `ExactClosedState.extra_ne_kernelPart`, `ExactClosedState.toExactFixedPoint`, `ExactClosedState.toNonProjectiveExact`, `ExactFixedPoint.data`, `ExactFixedPoint.closure_kernel_component_eq`, `NonProjectiveExact.exactFixedPoint`, `NonProjectiveExact.not_projectivelyClosed` | proved primitive closed-state carrier package plus named constructor, state-transform value `T_K(Σ)`, and same-witness strict-containment facts; exact fixed points expose one selected `ExactClosedState` witness, with detailed state facts read directly from fields on that witness |
| 1.1 | Remark: interpretation of exact solution | Expository guardrail | `ExactClosedState`, `ExactFixedPoint.data`, `ExactClosedState.closureOutput_eq_kernel_closedState`, `ExactClosedState.kernelSubstate_ssubset_closedState`, `ExactClosedState.extra_ne_kernelPart` docstrings/fields | documented and exported: exact means the kernel is preserved inside a richer closed state, with the same witness carrying `(K, Σ')` and `K ⊊ Σ'`, not that the closed state is exhausted by the kernel or a projective scalar |
| 2.1 | Lemma: holomorphicity implies phase/contrast compatibility | Analytic/geometric structure | `HolomorphicNormalizedOverlapData`, `HolomorphicNormalizedOverlapData.holomorphicCertificate`, `HolomorphicNormalizedOverlapData.certificate`, `PhaseContrastOverlapData`, `PhaseContrastOverlapData.normalizedOverlap`, `PhaseContrastOverlapData.phase_contrast_eq` | structured overlap theorem from reusable holomorphy and phase/contrast certificates; phase/contrast data exposes its stored overlap and pointwise decomposition directly without a duplicate proposition-level holomorphy API |
| 2.3 | Proposition: exact normalized coincidence is diagonal | Closure-forced regular overlap | `ClosureAdmissibleKernelStateData`, `ClosureAdmissibleKernelStateData.toKernelNormalizedOverlapData`, `ClosureAdmissibleKernelStateData.exact_coincidence`, `ClosureAdmissibleKernelStateData.toClosureForcedRegularityData`, `ClosureForcesAdmissibleKernelStates`, `ClosureForcesAdmissibleKernelStates.toClosureForcesRegularity`, `ClosureForcedRegularityData`, `ClosureForcedRegularityData.exactCoincidence`, `ClosureForcedRegularityData.kernel_diag_ne_zero`, `ClosureForcedRegularityData.normalized_coincidence_iff_diagonal`, `ClosureForcesRegularity` | regularity/separation now has the manuscript dependency direction in Lean: closure-admissible kernel states give nonzero diagonal, the normalized-overlap equality case, and logarithmic geometry, then derive the closure-forced regularity bridge |
| 2.4 | Corollary to diagonal coincidence | Derived overlap property | `ExactNormalizedCoincidenceData.diagonal_coincidence`, `ExactNormalizedCoincidenceData.normalized_coincidence_iff_diagonal`, `ExactNormalizedCoincidenceData.offDiagonal_ne_diagonalValue` | shared diagonal/off-diagonal logic centralized in `ExactNormalizedCoincidenceData` |
| 2.5 | Theorem: Euler cancellation on realized branch | Compatibility pressure | `EulerCancellationData.ofPhaseContrastOverlap`, `EulerCancellationData.euler_cancellation`, `EulerCancellationData.eulerDefect_eq_overlap_sub_phaseContrast_on_branch`, `EulerCancellationData.eulerDefect_eq_zero`, `PhaseContrastOverlapData.phase_contrast_eq` | structured cancellation theorem from the stored phase/contrast equality; kernel and closed-form overlap routes first build `PhaseContrastOverlapData`, and Euler consumes that core source directly |
| 3 | Realized hyperbolic class | Class definition/selection target | `HyperbolicBergmanClassData`, `HyperbolicBergmanClassData.boundaryPowerLawModel`, `HyperbolicBergmanClassData.localScalarRigidity`, `BoundaryBergmanPowerLawModel.toBoundaryBergmanPowerLawClassProp`, `BoundaryBergmanPowerLawClass.kernel_eq_powerLaw`, `BoundaryBergmanPowerLawClass.deformationConstant`, `BoundaryDeformationFactorConstant.rejectsHolomorphicBoundaryDeformation`, `LocalScalarObstructionRigidity.rejectsConstantFirstVariation`, `SelectionHypothesesData`, `hyperbolic_bergman_class_data_of_companions`, `selection_hypotheses_data_of_hyperbolicBergmanData` | companion-backed class: BSO power-law model/deformation rigidity + SOR local rigidity are kept as concrete data through global identification and final selection |
| 4.1 | Proposition: integral defining `T K_n(z,w)` diverges | Analytic obstruction | `ScalarObstructionIntegralData.integral_defining_TK_diverges`, `scalarObstructionIntegralDataOfSingularPowerCutoff` | structured bridge theorem from SOR boundary-layer asymptotic; the singular cutoff route is just the constructor, with divergence read from the generic data method |
| 4.2 | Proposition: asymptotic scalar divergence computation | Residue computation | `ScalarObstructionIntegralData.asymptotic_scalar_divergence`, `scalarObstructionIntegralDataOfSingularPowerCutoff` | proved normalized limit from SOR, read from the generic scalar-obstruction data method |
| 4.3 | Corollary: residue | Scalar residue extraction | `ScalarObstructionIntegralData.scalar_residue_ne_zero`, `scalarObstructionIntegralDataOfSingularPowerCutoff` | proved nonzero residue from SOR, read from the generic scalar-obstruction data method |
| 5.1 | Proposition: boundary/contact integral identity | Contact-volume channel | `StandardContactVolumeData`, `BoundaryLayerContactResidueData`, `BoundaryLayerContactResidueData.contactVolume_coefficient`, `BoundaryLayerContactResidueData.contactVolume_standardContactVolume`, `boundary_contact_integral_identity` | structured bridge theorem from the BSO-owned scalar boundary-layer contact-residue package, with FPL retaining only the Section 5 identity endpoint over the companion data |
| 5.2 | Theorem: residue as boundary contact volume | Geometric meaning of scalar residue | `BoundaryLayerContactResidueData.contactVolume_isStandard`, `BoundaryLayerContactResidueData.contactResidue_isScalar`, `BoundaryLayerContactResidueData.contactResidue_isStandard`, `BoundaryLayerContactResidueData.contactResidue_noNonRadialWitness`, `BoundaryLayerContactResidueData.contactResidue_coefficient_ne_zero`, `residue_as_boundary_contact_volume` | structured contact-volume theorem from a companion-owned boundary-layer contact-residue package; detailed scalar/non-radial and coefficient facts remain on the BSO bridge |
| 6.1 | Proposition: contrast-ball form for K_n on B_n | Intrinsic radial rewrite | `BallProfileForm`, `BallKernelRealization`, `intrinsicRadius`, `ComplexContrastBallKernelForm`, `ComplexIntrinsicRadialForm.kernel_eq_profile`, `euclideanBergmanPowerLawComplexContrastBallForm`, `DiagonalRadialBallKernelForm`, `DiagonalIntrinsicRadialForm.kernel_diag_eq_profile`, `euclideanBergmanPowerLawDiagonalRadialBallForm`, `complexIntrinsicRadialForm_of_closedFormEuclideanBall`, `diagonalIntrinsicRadialForm_of_closedFormEuclideanBall`, `ClosedFormEuclideanBergmanPowerLawData` | structured theorem from one generic ball-profile carrier specialized to full complex contrast and diagonal radial profiles; the companion closed-form source is passed directly to the FPL constructors |
| 6.2 | Corollary: scalar divergence in intrinsic radius | Intrinsic obstruction | `IntrinsicRadialDivergence.residualScalar`, `IntrinsicRadialDivergence.residualScalar_ne_one`, `IntrinsicRadialDivergence.boundaryResidue_ne_zero`, `IntrinsicRadialDivergence.residualScalarClosureData`, `IntrinsicRadialDivergence.residualScalarClosure`, `IntrinsicRadialDivergence.projectivelyClosed`, `IntrinsicRadialDivergence.contradictsNonProjectiveExact`, `exactness_exclusion`, `SelectionFromLadderData.rejectsIntrinsicRadialDivergence`, `scalar_divergence_in_intrinsic_radius` | structured bridge from Section 4 residue to explicit residual scalar closure data; unified and selection-hypothesis contradictions are obtained by applying the generic exactness exclusion to stored non-projective exactness |
| 7.1 | Theorem: residual scalar obstruction | Realized residue forces scalar obstruction | `BoundaryResidueIsotropyData`, `BoundaryResidueIsotropyData.canonicalResidue_scalar`, `BoundaryResidueIsotropyData.boundaryResidue_scalar`, `BoundaryResidueIsotropyData.toClosureResidueScalarityData`, `BoundaryResidueIsotropyData.toScalarOnlyObstruction`, `ClosureResidueScalarityData`, `ClosureResidueScalarityData.toScalarOnlyObstruction`, `ClosureResidueScalarityData.noNonRadialBoundaryResidue`, `selection_hypotheses_data_of_boundaryResidueIsotropy`, `residual_scalar_obstruction` | scalar-only obstruction can now be supplied by the residue-isotropy source: naturality plus no-angular-invariant residue derives the scalarity bridge consumed by selection hypotheses and the final ladder |
| 7.2 | Corollary: exactness exclusion | Rules out scalar freedom | `exactness_exclusion`, `IntrinsicRadialDivergence.contradictsNonProjectiveExact`, `SelectionHypothesesData.nonProjectiveExact` | logical theorem proved once; selection hypotheses and ladder data consume the exclusion through their stored non-projective exactness field |
| 8.1 | Theorem: unified exact normalization | Collapses normalization channels | `UnifiedExactNormalizationData`, `UnifiedExactNormalizationData.nonProjectiveExact`, `UnifiedExactNormalizationData.scalarOnly`, `UnifiedExactNormalizationData.selection`, `unified_exact_normalization_data`, `ChannelSelection.selectedChannel_exact`, `ChannelSelection.toReproductionChannelUnique`, `ScalarOnlyObstruction.rejectsHolomorphicNonconstantDeformation`, `SelectionHypothesesData.toUnifiedExactNormalizationData` | structured theorem from exactness, scalar-only obstruction, and channel selection; detailed exact-state, scalar, and selected-channel facts are read from the stored fields instead of duplicated on proposition wrappers |
| 8.2 | Theorem: reproduction-channel uniqueness | Single-channel bridge | `ReproductionChannel.closes_normalizedKernel`, `ChannelSelection.selectedChannel_exact`, `ChannelSelection.allChannels_eq_selected`, `ChannelSelection.toReproductionChannelUnique`, `ReproductionChannelUnique` | proved bridge, consumed through concrete `ChannelSelection`; the proposition endpoint remains only as the paper theorem target |
| 8.4 | Definition: section absorption form | Defines absorber `Ξ_A` | `SectionAbsorptionForm`, `SectionAbsorptionForm.BallModel`, `SectionAbsorptionForm.BoundaryModel`, `SectionAbsorptionForm.absorberChannel_eq_channel`, `SectionAbsorptionForm.boundaryContactDegree_eq_absorberDegree`, `SectionAbsorptionForm.ofGeometry`, `ExteriorAbsorptionData`, `ReproductionGeometry.ofBergmanKernel`, `ReproductionGeometry.ofHermitianKernel`, `ReproductionGeometry.potential_eq_log_kernel_diagonal` | strengthened into theorem-ready exterior absorption package with Euclidean ball/sphere models, named absorber/channel fields, and geometry-first construction |
| 8.5 | Lemma: rank-one exterior nilpotence | Selected residue-line absorber | `ExactClosureAbsorberData`, `ExactClosureAbsorberData.absorberFactorsThroughResidueLine_holds'`, `ExactClosureAbsorberData.absorber_exteriorRank_eq_one`, `ExactClosureAbsorberData.toRankOneExteriorData`, `RankOneExteriorData.boundaryContactDegree_eq_one`, `RankOneExteriorData.absorber_exteriorRank_eq_one` | rank-one exterior data is now derived from an exact-closure absorber source that factors the selected absorber through the scalar residue line, rather than identifying the full Kähler Hessian with a rank-one object |
| 8.6 | Theorem: single-channel exterior absorption | Forces `n - 1 = 1` | `ExactClosureAbsorberData.toExteriorAbsorptionData`, `ExactClosureAbsorberData.complexDimension_eq_two`, `ExteriorAbsorptionData.boundaryContactDegree_eq_one`, `ExteriorAbsorptionData.complexDimension_eq_two`, `PaperLadder.channelSelection`, `PaperLadder.exteriorAbsorption` | structured theorem from the selected residue-line absorber package; the existing exterior absorption data remains the downstream API consumed by dimension forcing and the paper ladder |
| 9.1 | Theorem: dimension forcing | Deduces complex dimension `n = 2` | `dimension_forcing`, `SingleChannelExteriorAbsorption.complexDimension_eq_two`, `ExteriorAbsorptionData.complexDimension_eq_two`, `SelectionFromLadderData.ladder` | arithmetic core proved and exposed directly from packaged exterior absorption data, with final ladder consumers reading the exterior package through `D.ladder.exteriorAbsorption` |
| 10.1 | Theorem: curvature forcing | Fixes `g* := 2/3 g_K`, `K_hol = -1` | `CurvatureNormalizationData`, `CurvatureNormalizationData.curvatureScale_eq`, `CurvatureNormalizationData.holomorphicSectionalCurvature_eq_neg_one`, `curvature_normalization_of_global_powerLaw`, `PaperLadder.globalPowerLaw`, `selection_from_ladder_data_of_hypothesesData` | structured from dimension forcing + GBR global power-law data, with route-specific provenance read from GBR constructors/proof-data before entering the flat `PaperLadder` |
| 11.1 | Theorem: forced raw kernel diagonal and metric potential | Computes `K(z,z)` and `g*` in dimension 2 | `ReproductionGeometry.ofBergmanKernel`, `ReproductionGeometry.ofHermitianKernel`, `ReproductionGeometry.potential_eq_log_kernel_diagonal`, `global_ch2_identification`, `canonical_ch2_normalization`, `ClosedFormEuclideanBergmanPowerLawData.modelKernel_diag_eq`, `ClosedFormEuclideanBergmanPowerLawData.modelKernel_diag_eq_intrinsicRadius`, `ClosedFormEuclideanBergmanPowerLawData.kernel_diag_eq_closedForm`, `ClosedFormEuclideanBergmanPowerLawData.kernel_diag_eq_intrinsicRadius`, `GlobalBergmanPowerLaw.ofClosedFormEuclideanBall_kernel_diag_ne_zero`, `GlobalBergmanPowerLaw.kernel_eq_powerLaw`, `GlobalBergmanPowerLaw.kernel_hermitian`, `CanonicalCH2NormalizationData.globalIdentification` | structured kernel equality, Hermitian symmetry, explicit Euclidean closed-form and intrinsic-radius diagonal formulas, and generic global/canonical logarithmic-potential routes built from the chosen `ReproductionGeometry` |
| 12.1 | Proposition: completeness | Structured global completeness package | `completeGlobalModel`, `completeGlobalModel_pointUniformity`, `completeGlobalModel_completeSpace`, `CompleteGlobalModel`, `CompleteGlobalModel.toGlobalComplete`, `globalCH2TopologyData`, `globalCH2TopologyData_completeModel`, `GlobalCH2TopologyData.toGlobalComplete`, `GlobalCH2TopologyData.complete_holds`, `GlobalCH2TopologyData.completeSpace`, `CanonicalCH2NormalizationData.globalIdentification` | imported from GBR `GlobalCH2TopologyData` as concrete completeness data plus mathlib `CompleteSpace` witness; detailed topology is read from `D.canonical.globalIdentification.globalTopology` |
| 12.2 | Proposition: global normalized domain is unit ball | Structured normalized ball-domain package | `normalizedBallModel`, `normalizedBallModel_pointTopology`, `normalizedBallModel_normalizedBallHomeomorph`, `NormalizedBallModel`, `NormalizedBallModel.toNormalizedDomainIsBall`, `globalCH2TopologyData`, `globalCH2TopologyData_normalizedBallModel`, `GlobalCH2TopologyData.toNormalizedDomainIsBall`, `GlobalCH2TopologyData.normalizedDomainIsBall_holds`, `GlobalCH2TopologyData.normalizedBallHomeomorph`, `GlobalCH2TopologyData.normalizedBallHomeomorph_toFun`, `GlobalCH2TopologyData.normalizedBallMap`, `GlobalCH2TopologyData.normalizedBallInverse`, `GlobalCH2TopologyData.normalizedBall_left_inv`, `GlobalCH2TopologyData.normalizedBall_right_inv`, `GlobalCH2TopologyData.normalizedBallMap_bijective`, `GlobalCH2TopologyData.normalizedBallMap_continuous`, `GlobalCH2TopologyData.normalizedBallInverse_continuous`, `CanonicalCH2NormalizationData.globalIdentification` | imported from GBR `GlobalCH2TopologyData` as a concrete homeomorphism/inverse-map package to the norm-compatible `ComplexEuclideanOpenUnitBall 2`; detailed maps live on `globalTopology` |
| 12.3 | Corollary: simple connectedness | Structured simple-connectedness package | `simplyConnectedGlobalModel`, `simplyConnectedGlobalModel_pointTopology`, `simplyConnectedGlobalModel_simplyConnectedSpace`, `SimplyConnectedGlobalModel`, `SimplyConnectedGlobalModel.toGlobalSimplyConnected`, `globalCH2TopologyData`, `globalCH2TopologyData_simplyConnectedModel`, `GlobalCH2TopologyData.toGlobalSimplyConnected`, `GlobalCH2TopologyData.simplyConnected_holds`, `GlobalCH2TopologyData.simplyConnectedSpace`, `CanonicalCH2NormalizationData.globalIdentification` | imported from GBR `GlobalCH2TopologyData` as concrete simple-connectedness data plus mathlib `SimplyConnectedSpace` witness |
| 13.1 | Theorem: non-projective reproduction forces `CH^2` | Main theorem | `ScalarOnlyObstruction.boundaryResidue_scalar`, `ScalarOnlyObstruction.noNonRadialBoundaryResidue`, `ScalarOnlyObstruction.deformationConstant_of_factorization`, `ScalarOnlyObstruction.rejectsHolomorphicNonconstantDeformation`, `BoundaryBergmanPowerLawClass.deformationConstant`, `BoundaryDeformationFactorConstant.rejectsHolomorphicBoundaryDeformation`, `LocalScalarObstructionRigidity.rejectsConstantFirstVariation`, `SelectionFromLadderData`, `SelectionFromLadderData.unified`, `SelectionFromLadderData.ladder`, `SelectionFromLadderData.hyperbolicData`, `SelectionFromLadderData.rejectsIntrinsicRadialDivergence`, `SelectionFromLadderData.canonical`, `PaperLadder`, `SelectionHypothesesData`, `selection_from_ladder_data_core`, `selection_from_ladder_data_of_hypothesesData`, `canonical_ch2_normalization`, `CanonicalCH2NormalizationData.globalIdentification` | top-level composition returns structured canonical data while detailed scalar, hyperbolic, exterior, topology, and geometry facts remain on the stored flat ladder fields |
| 13.2 | Corollary: four real dimensions | Physical dimension statement | `CanonicalCH2NormalizationData.realDimension_eq_four` | arithmetic corollary proved from complex dimension 2 |

## Companion Claim Tables

- [../scalar-obstruction-rigidity/claims.md](../scalar-obstruction-rigidity/claims.md) - local perturbative scalar
  obstruction rigidity, likely feeding FPL claims 3, 4.1-4.3, 7.1, and 8.1.
- [../boundary-scalar-obstruction-rigidity/claims.md](../boundary-scalar-obstruction-rigidity/claims.md) - boundary/contact
  scalar obstruction rigidity, likely feeding FPL claims 5.1-5.2, 7.1, and
  8.1.
- [../global-bergman-rigidity/claims.md](../global-bergman-rigidity/claims.md) - global radial-weight and Bergman
  rigidity program, likely feeding FPL claims 10.1-13.1.

## Maintenance Audit Gates

1. New theorem-ladder inputs should enter as named packages owned by the
   appropriate FPL or companion module.
2. Global analytic/topological inputs should stay separate from formal
   composition layers so upstream candidates remain clear.
3. Reusable structured inputs should move toward upstream candidates once their
   owning paper layer no longer depends on FPL-specific vocabulary.

## Navier-Stokes Bridge Handoff

The Navier-Stokes dominant-balance paper consumes the fixed-point law through
`FPLBridgeTheoremAnchor` and `FPLBridgeSourceAudit`.  The handoff is not a
fluid regularity proof by itself: it records that the DRK-to-Navier-Stokes
bridge must use the same `SelectionFromLadderData`,
`PhaseContrastOverlapData`, `EulerCancellationData`, exact non-projective
closure, selected branch, phase/contrast observable layer, and canonical
real-dimension-four normalization in both the all-data realization theorem and
the exact projected-equation theorem.  The bridge still has to prove all
official periodic data are realized and that the first correction is the exact
standard Navier-Stokes equation with no force/source leakage.

## Recent Integration Evidence

- Claim 1 now has a named primitive constructor, `exactClosedState`, with
  fields for the stored input state, closed state, kernel part, maintained
  kernel, state transform, and extra state.  The retained
  `ExactClosedState.closureOutput_eq_kernel_closedState` and
  `ExactClosedState.kernelSubstate_ssubset_closedState` facts record the paper's
  point directly:
  `T_K(Σ) = (K, Σ')` preserves the maintained kernel inside the closed state,
  while `Σ'` also contains a concrete representative outside the
  maintained-kernel substate.
- FPL 12.1-12.3 and GBR.7 now expose named global-topology constructors:
  `completeGlobalModel`, `simplyConnectedGlobalModel`,
  `normalizedBallModel`, and `globalCH2TopologyData`, with simp projections
  for the stored completeness, simple-connectedness, normalized-ball, and
  combined topology witnesses.
- Claim 2.3 now routes exact normalized coincidence through the generic
  `KernelNormalizedOverlapData` package and
  `ExactNormalizedCoincidenceData.ofKernelNormalizedOverlap`; any balanced
  denominator symmetry is an input-level analytic choice rather than a separate
  FPL theorem surface.
- Claim 8.5 now keeps the library API directly on the
  `RankOneExteriorData` fields and consequence methods, including
  `RankOneExteriorData.boundaryContactDegree_eq_one` and
  `RankOneExteriorData.absorber_exteriorRank_eq_one`.
- Claim 2.3 now records the obstruction to deriving exact coincidence from the
  lightweight left-diagonal closed-form normalizer:
  `KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_center_left`
  proves the center row is identically one. Exact coincidence therefore remains
  routed through an explicit
  analytic witness or a stronger non-left normalization package.
- FPL Sections 8.6 and 13.1 now retain the data-carrying exterior absorption
  route directly on the flat `PaperLadder` fields.

- The Section 8 exterior-absorption package now keeps the channel/form
  compatibility and one-dimensional boundary/contact witnesses on the stored
  `ExteriorAbsorptionData` and `ChannelSelection` fields. The theorem
  consequences are read from `ExteriorAbsorptionData` and `ChannelSelection`
  through `PaperLadder`.
- `SelectionHypothesesData` now keeps the proof-carrying fields directly:
  exact-state consequences live on `NonProjectiveExact` and final-ladder
  consequences live on `SelectionFromLadderData`.
- The common exactness layer now exposes a selected closed-state witness from
  `ExactFixedPoint` through `ExactFixedPoint.data`; same-witness
  state-transform, pair-output, strict-containment, non-exhaustion, and
  extra-state facts now live on the selected `ExactClosedState` witness.
- The non-projective exactness package now exposes only the primitive exact
  fixed point and the projective-closure exclusion through
  `NonProjectiveExact.exactFixedPoint` and
  `NonProjectiveExact.not_projectivelyClosed`; exact closed-state details are
  read from `ExactFixedPoint.data` and `ExactClosedState`.
- Unified normalization now keeps only the exactness, scalar-only obstruction,
  and selected channel fields; exact-state facts are read from
  `UnifiedExactNormalizationData.nonProjectiveExact.exactFixedPoint.data`,
  and `SelectionHypothesesData` keeps the `NonProjectiveExact` field as the
  library API.
- The final ladder output keeps the source ladder and canonical output, while
  exact closed-state facts are read from `ExactFixedPoint.data` and
  `ExactClosedState`.

- Data-carrying selection hypotheses now feed Section 8.1 and the final ladder
  through the concrete data route via
  `SelectionHypothesesData.toUnifiedExactNormalizationData`,
  and `selection_from_ladder_data_of_hypothesesData`.
- FPL Sections 12.1-12.3 now expose the concrete GBR topology/domain witnesses
  through `GlobalCH2TopologyData`, with global, canonical, and final-ladder
  topology aliases removed. The detailed witnesses now live on
  `SelectionFromLadderData.canonical.globalIdentification.globalTopology`.

- FPL Section 6 now exposes the closed-form Euclidean intrinsic-radial witness
  data directly from `ClosedFormEuclideanBergmanPowerLawData`, with a generic
  `BallKernelRealization` carrier supplying the common realization shape through
  the complex and diagonal closed-form constructors.
- FPL Section 13.1 now routes concrete hyperbolic Bergman data and BSO/SOR
  boundary-rigidity data through `SelectionHypothesesData` and the generic final
  selection constructor:
  `SelectionHypothesesData`,
  `selection_hypotheses_data_of_hyperbolicBergmanData`, and
  `selection_from_ladder_data_of_hypothesesData`.

- The BSO/SOR boundary-rigidity route now exposes its concrete boundary model
  and local-rigidity data before entering the generic constructors:
  `hyperbolic_bergman_class_data_of_companions` and
  `selection_hypotheses_data_of_hyperbolicBergmanData`.

  Closed-form final selection now runs through the flat `PaperLadder` route.
- The SOR monomial proof package now identifies the final positive-mode
  witness family with the earlier linear and higher nonconstancy stages through
  `MonomialRigidityProofData.monomialRigidityData_eq_inputs`,
  `MonomialRigidityProofData.monomialRigidityData_nonconstantData_one`,
  `MonomialRigidityProofData.monomialRigidityData_nonconstantData_higher`,
  `MonomialRigidityProofData.monomialRigidityData_linear_mixedCoefficient`,
  and
  `MonomialRigidityProofData.monomialRigidityData_higher_mixedCoefficient`.
- FPL curvature and final-selection routes now consume data-carrying GBR proof
  packages directly as `GlobalBergmanPowerLaw` fields on `PaperLadder`, with
  `curvature_normalization_of_global_powerLaw` and
  `selection_from_ladder_data_of_hypothesesData`.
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
- The FPL final-selection layer now routes global power-law provenance through
  the flat `PaperLadder.globalPowerLaw` field and the data-hypothesis route
  `selection_from_ladder_data_of_hypothesesData`.
- The route-specific final-selection constructors have been reduced to direct
  `PaperLadder` construction from channel selection, exterior absorption,
  global power-law, and global topology data.
- The closed-form Euclidean-ball final-selection routes now factor through
  `GlobalBergmanPowerLaw.ofClosedFormEuclideanBall`,
  `PaperLadder`, and
  `selection_from_ladder_data_of_hypothesesData`. Concrete kernel consequences
  are read from the closed-form and GBR records, such
  as `ClosedFormEuclideanBergmanPowerLawData.kernel_diag_ne_zero`,
  `GlobalBergmanPowerLaw.kernel_eq_powerLaw`, and
  `GlobalBergmanPowerLaw.kernel_hermitian`.
- FPL hyperbolic-class, selection-hypothesis, and final-ladder routes now
  consume data-carrying BSO proof packages by reading their stored boundary
  model and scalar boundary fields, then applying the generic
  `hyperbolic_bergman_class_data_of_companions` and
  `selection_hypotheses_data_of_hyperbolicBergmanData` constructors.

  Boundary-kernel and deformation-rigidity facts are read directly from
  `BoundaryRigidityProofData`, `HyperbolicBergmanClassData`, and
  `SelectionHypothesesData`.
- The closed-form and Section 8 exterior-absorption FPL routes now also accept
  data-carrying BSO proof packages by first building
  `SelectionHypothesesData` through the generic hyperbolic-data route and then applying
  `selection_from_ladder_data_of_hypothesesData`.
