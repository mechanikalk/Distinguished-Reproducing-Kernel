# Global Bergman Rigidity Claims

Source PDF: `../../source/companions/Global_Bergman_Rigidity-1.pdf`

Paper: Karl J. Kreder III, "Toward Global Bergman Rigidity from Scalar
Obstruction", April 23, 2026.

## Role In The FPL Graph

This paper should own the global step from radial-weight rigidity to Bergman
power-law form. FPL should import its global rigidity output before proving the
final complex-hyperbolic identification.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | FPL Dependency |
| --- | --- | --- | --- | --- |
| GBR.1 | Theorem: global radial-weight rigidity | Global Bergman radial weight forces power-law kernel through a structured radial profile and reconstruction bridge | `RadialWeightPowerLawIdentity`, `BergmanRadialWeight.toGlobalBergmanPowerLaw`, `RadialWeightRigidityProofData`, `radial_weight_rigidity_proof_data`, `RadialWeightRigidityProofData.toGlobalBergmanPowerLaw`, `global_radial_weight_rigidity` | Supports FPL 10.1-11.1 |
| GBR.2 | Remark: global problem reduces to proving Bergman radial weight | Records bridge from scalar obstruction to global radial-weight form | `GlobalRadialWeight`, `BergmanRadialWeight`, `RadialWeightPowerLawIdentity` | Supports FPL 10.1 |
| GBR.3 | Lemma: convolution-size estimate | Finite coefficient convolution collapses to the leading order-`J` term once off-leading summands vanish | `FiniteCoefficientConvolution`, `ConvolutionSizeEstimate`, `TaylorPathForcingData.convolution_size_estimate` | Supports GBR.5 |
| GBR.4 | Lemma: order-J coefficient correction changes boundary deformation factor | Connects coefficient perturbation to nonconstant boundary factor | `OrderJCoefficientCorrection.changes_boundary_deformation` | Uses BSO.5/BSO.6 |
| GBR.5 | Lemma: order-J radial correction forces order-J coefficient correction | Taylor-path forcing step, now through an explicit nonzero boundary-transfer witness routed through the BSO two-axis witness interface rather than an arbitrary forcing map | `OrderJRadialCorrection`, `OrderJBoundaryTransfer`, `OrderJBoundaryTransfer.twoAxisFrame`, `OrderJBoundaryTransfer.nonRadialWitness`, `TaylorPathBoundaryTransferData.toTaylorPathForcingData`, `TaylorPathInductionHypotheses.boundaryTransfer_valuesSeparate`, `TaylorPathInductionHypotheses.boundaryTransfer_isNonRadial` | Supports GBR.6 |
| GBR.6 | Theorem: Taylor-path induction scheme for global Bergman rigidity | Vanishing of all Taylor corrections gives global Bergman form through explicit Taylor-completion data | `TaylorPathCompletionData`, `TaylorPathInductionHypotheses.convolution_size_estimate`, `TaylorPathInductionHypotheses.toGlobalBergmanPowerLaw`, `TaylorPathRigidityProofData`, `taylor_path_rigidity_proof_data`, `TaylorPathRigidityProofData.toGlobalBergmanPowerLaw` | Feeds FPL 11.1-13.1 |
| GBR.7 | Remark: global topology/domain package | Marks imported global-geometry obligations for FPL's final identification through named constructors and projection lemmas | `completeGlobalModel`, `simplyConnectedGlobalModel`, `normalizedBallModel`, `globalCH2TopologyData`, `GlobalCH2TopologyData.completeSpace`, `GlobalCH2TopologyData.simplyConnectedSpace`, `GlobalCH2TopologyData.normalizedBallHomeomorph` | Supplies FPL 12.1-12.3 |

## Constructed Bridges

- `Drk.Papers.GlobalBergmanRigidity.Basic` now uses data-carrying interfaces
  for global power-law kernels,
  radial-weight selection, convolution estimates, order-`J` correction forcing,
  and Taylor-path induction.
- `GlobalCH2TopologyData` packages the global completeness, simple
  connectedness, and normalized-domain-as-ball obligations imported by FPL
  claims 12.1-12.3.  These are no longer bare propositions: completeness is a
  `CompleteSpace` witness, simple connectedness is mathlib's
  `SimplyConnectedSpace`, and ball identification is a concrete homeomorphism
  to the norm-compatible `ComplexEuclideanOpenUnitBall 2`.
- `completeGlobalModel`, `simplyConnectedGlobalModel`, `normalizedBallModel`,
  and `globalCH2TopologyData` are concrete constructors for the final global
  topology package.  Their simp projection lemmas make FPL's downstream
  imports use the actual mathlib structures without re-unpacking anonymous
  witnesses.
- `RadialWeightPowerLawIdentity` closes the formal part of GBR.1: it records a
  radius, the actual radial weight, a radial profile, the selected power-law
  profile, the pointwise equality between those profiles, and the reconstruction
  bridge from that pointwise power-law profile to kernel equality.
- `global_radial_weight_rigidity` turns a `GlobalRadialWeight` package into a
  `GlobalBergmanPowerLaw` package by applying the structured radial-profile
  identity, rather than unpacking an arbitrary proposition.
- `TaylorPathInductionHypotheses.corrections_vanish` proves that every Taylor
  correction is zero from concrete `TaylorPathBoundaryTransferData`: a nonzero
  correction produces an order-`J` coefficient correction, hence a non-radial
  boundary deformation, contradicting the scalar boundary obstruction through
  the BSO factorization layer.
- `TaylorPathCompletionData` packages the analytic reconstruction theorem for
  a Taylor path: it records the reconstructed kernel, equality with the problem
  kernel, and the collapse to the base Bergman power-law model once every
  correction coefficient is zero.
- `FiniteCoefficientConvolution` closes the algebraic part of GBR.3: it records
  left and right finite coefficient profiles, a leading summand, and vanishing
  of all off-leading summands.  `FiniteCoefficientConvolution.convolutionSum_eq_leadingCoefficient`
  uses Mathlib's `Finset.sum_eq_single` to collapse the finite convolution sum.
- `ConvolutionSizeEstimate` is now indexed by the order `J` and carries this
  finite convolution data, rather than an arbitrary proposition.
- `OrderJBoundaryTransfer` is the mixed-coefficient witness for GBR.5: it
  records two equal-radius boundary points, a nonzero transfer coefficient, and
  value identities `value first = transferCoefficient * correctionAt J` and
  `value second = 0`.  Mathlib's `mul_ne_zero` then proves separated boundary
  values from a nonzero order-`J` correction.
- `TaylorPathBoundaryTransferData.toTaylorPathForcingData` turns these concrete
  orderwise transfer witnesses into the forcing data consumed by the
  Taylor-path induction.
- `taylor_path_global_bergman_rigidity` then converts correction-vanishing into
  global Bergman power-law form.
- `GlobalBergmanPowerLaw.ofClosedFormBall` imports the closed-form complex-ball
  kernel package from BSO, so the global paper can share the same
  `(1 - sum_i star z_i * w_i)^(-gamma)` model instead of duplicating it.
  The global power-law package now carries Hermitian symmetry of the selected
  model kernel and exports it back to the reproduction kernel.
- `GlobalBergmanPowerLaw.ofClosedFormEuclideanBall` imports the parallel
  Euclidean closed-form package from BSO, using the norm-compatible
  `EuclideanSpace Complex (Fin n)` ball model and its nonzero diagonal
  denominator theorem.  It also exports nonzero diagonal values for the
  imported reproduction kernel.

## Export Candidates

- `BergmanPowerLawData`
- `GlobalRadialWeight`
- `BergmanRadialWeight`
- `RadialWeightPowerLawIdentity`
- `RadialWeightPowerLawIdentity.radialWeight_eq_powerLawProfile`
- `RadialWeightPowerLawIdentity.kernel_eq_powerLaw`
- `BergmanRadialWeight.radialWeight`
- `BergmanRadialWeight.radius`
- `BergmanRadialWeight.radialWeight_eq_powerLawProfile`
- `GlobalBergmanPowerLaw`
- `GlobalBergmanPowerLaw.exponent_ne_zero`
- `GlobalBergmanPowerLaw.modelKernel_hermitian`
- `GlobalBergmanPowerLaw.kernel_eq_powerLaw`
- `GlobalBergmanPowerLaw.kernel_hermitian`
- `RadialWeightRigidityProofData`
- `RadialWeightRigidityProofData.radialWeight_eq_inputs`
- `RadialWeightRigidityProofData.radialWeight_eq_powerLawProfile`
- `RadialWeightRigidityProofData.globalPowerLaw_powerLaw`
- `RadialWeightRigidityProofData.exponent_ne_zero`
- `RadialWeightRigidityProofData.modelKernel_hermitian`
- `RadialWeightRigidityProofData.toGlobalBergmanPowerLaw`
- `RadialWeightRigidityProofData.kernel_eq_powerLaw`
- `RadialWeightRigidityProofData.kernel_hermitian`
- `radial_weight_rigidity_proof_data`
- `radial_weight_rigidity_proof_data_inputs`
- `radial_weight_rigidity_proof_data_radialWeight`
- `radial_weight_rigidity_proof_data_globalPowerLaw`
- `radial_weight_rigidity_proof_data_globalPowerLaw_powerLaw`
- `radial_weight_rigidity_proof_data_toGlobalBergmanPowerLaw`
- `radial_weight_rigidity_proof_data_kernel_eq_powerLaw`
- `radial_weight_rigidity_proof_data_kernel_hermitian`
- `CompleteGlobalModel`
- `completeGlobalModel`
- `completeGlobalModel_pointUniformity`
- `completeGlobalModel_completeSpace`
- `CompleteGlobalModel.toGlobalComplete`
- `CompleteGlobalModel.completeSpace_holds`
- `SimplyConnectedGlobalModel`
- `simplyConnectedGlobalModel`
- `simplyConnectedGlobalModel_pointTopology`
- `simplyConnectedGlobalModel_simplyConnectedSpace`
- `SimplyConnectedGlobalModel.toGlobalSimplyConnected`
- `SimplyConnectedGlobalModel.simplyConnectedSpace_holds`
- `NormalizedBallModel`
- `normalizedBallModel`
- `normalizedBallModel_pointTopology`
- `normalizedBallModel_normalizedBallHomeomorph`
- `NormalizedBallModel.toNormalizedDomainIsBall`
- `NormalizedBallModel.normalizedBallMap`
- `NormalizedBallModel.normalizedBallInverse`
- `NormalizedBallModel.normalizedBall_left_inv`
- `NormalizedBallModel.normalizedBall_right_inv`
- `NormalizedBallModel.normalizedBallMap_bijective`
- `NormalizedBallModel.normalizedBallMap_continuous`
- `NormalizedBallModel.normalizedBallInverse_continuous`
- `GlobalComplete`
- `GlobalComplete.model`
- `GlobalComplete.completeSpace`
- `GlobalSimplyConnected`
- `GlobalSimplyConnected.model`
- `GlobalSimplyConnected.simplyConnectedSpace`
- `NormalizedDomainIsBall`
- `NormalizedDomainIsBall.model`
- `NormalizedDomainIsBall.normalizedBallMap`
- `NormalizedDomainIsBall.normalizedBallInverse`
- `NormalizedDomainIsBall.normalizedBall_left_inv`
- `NormalizedDomainIsBall.normalizedBall_right_inv`
- `NormalizedDomainIsBall.normalizedBallMap_bijective`
- `NormalizedDomainIsBall.normalizedBallMap_continuous`
- `NormalizedDomainIsBall.normalizedBallInverse_continuous`
- `GlobalCH2TopologyData`
- `globalCH2TopologyData`
- `globalCH2TopologyData_completeModel`
- `globalCH2TopologyData_simplyConnectedModel`
- `globalCH2TopologyData_normalizedBallModel`
- `GlobalCH2TopologyData.toGlobalComplete`
- `GlobalCH2TopologyData.complete_holds`
- `GlobalCH2TopologyData.completeSpace`
- `GlobalCH2TopologyData.toGlobalSimplyConnected`
- `GlobalCH2TopologyData.simplyConnected_holds`
- `GlobalCH2TopologyData.simplyConnectedSpace`
- `GlobalCH2TopologyData.toNormalizedDomainIsBall`
- `GlobalCH2TopologyData.normalizedDomainIsBall_holds`
- `GlobalCH2TopologyData.normalizedBallHomeomorph`
- `GlobalCH2TopologyData.normalizedBallHomeomorph_toFun`
- `GlobalCH2TopologyData.normalizedBallMap`
- `GlobalCH2TopologyData.normalizedBallInverse`
- `GlobalCH2TopologyData.normalizedBall_left_inv`
- `GlobalCH2TopologyData.normalizedBall_right_inv`
- `GlobalCH2TopologyData.normalizedBallMap_bijective`
- `GlobalCH2TopologyData.normalizedBallMap_continuous`
- `GlobalCH2TopologyData.normalizedBallInverse_continuous`
- `BergmanRadialWeight.toGlobalBergmanPowerLaw`
- `BergmanPowerLawData.ofClosedFormBall`
- `GlobalBergmanPowerLaw.ofClosedFormBall`
- `BergmanPowerLawData.ofClosedFormEuclideanBall`
- `GlobalBergmanPowerLaw.ofClosedFormEuclideanBall`
- `GlobalBergmanPowerLaw.ofClosedFormEuclideanBall_kernel_diag_ne_zero`
- `FiniteCoefficientConvolution`
- `FiniteCoefficientConvolution.convolutionSum`
- `FiniteCoefficientConvolution.convolutionSum_eq_leadingCoefficient`
- `FiniteCoefficientConvolution.convolutionSum_ne_zero`
- `ConvolutionSizeEstimate`
- `ConvolutionSizeEstimate.holds`
- `ConvolutionSizeEstimate.convolution_ne_zero_of_leading_ne_zero`
- `TaylorPathExpansion`
- `TaylorPathCompletionData`
- `TaylorPathCompletionData.reconstructed_eq_base`
- `TaylorPathCompletionData.kernel_eq_base_of_all_corrections_zero`
- `TaylorPathExpansion.kernel_eq_base_of_all_corrections_zero`
- `OrderJRadialCorrection`
- `OrderJCoefficientCorrection`
- `OrderJBoundaryTransfer`
- `OrderJBoundaryTransfer.twoAxisFrame`
- `OrderJBoundaryTransfer.valuesSeparate`
- `OrderJBoundaryTransfer.twoAxisFrame_valuesSeparate`
- `OrderJBoundaryTransfer.nonRadialWitness`
- `OrderJBoundaryTransfer.isNonRadial`
- `OrderJCoefficientCorrection.changes_boundary_deformation`
- `OrderJCoefficientCorrection.ofBoundaryTransfer`
- `TaylorPathForcingData`
- `TaylorPathBoundaryTransferData`
- `TaylorPathBoundaryTransferData.toTaylorPathForcingData`
- `TaylorPathBoundaryTransferData.orderJ_coefficient_correction`
- `TaylorPathBoundaryTransferData.toTaylorPathForcingData_convolutionEstimate`
- `TaylorPathBoundaryTransferData.toTaylorPathForcingData_coefficientCorrectionOfRadialCorrection`
- `TaylorPathBoundaryTransferData.toTaylorPathForcingData_orderJ_coefficient_correction`
- `TaylorPathBoundaryTransferData.orderJ_coefficient_correction_radialCorrection`
- `TaylorPathBoundaryTransferData.orderJ_coefficient_correction_deformationFactor`
- `TaylorPathBoundaryTransferData.convolution_size_estimate`
- `TaylorPathForcingData.orderJ_radial_correction_forces_orderJ_coefficient_correction`
- `TaylorPathForcingData.convolution_size_estimate`
- `TaylorPathInductionHypotheses`
- `TaylorPathInductionHypotheses.forcing_eq_boundaryTransfer`
- `TaylorPathInductionHypotheses.boundaryTransferAt`
- `TaylorPathInductionHypotheses.forcing_convolutionEstimate_eq_boundaryTransfer`
- `TaylorPathInductionHypotheses.forcing_coefficientCorrection_eq_boundaryTransfer`
- `TaylorPathInductionHypotheses.convolution_size_estimate`
- `TaylorPathInductionHypotheses.convolution_ne_zero_of_leading_ne_zero`
- `TaylorPathInductionHypotheses.boundaryTransfer_valuesSeparate`
- `TaylorPathInductionHypotheses.boundaryTransfer_isNonRadial`
- `TaylorPathInductionHypotheses.boundaryDeformationConstant`
- `TaylorPathInductionHypotheses.orderJCoefficientCorrection`
- `TaylorPathInductionHypotheses.orderJCoefficientCorrection_eq_boundaryTransfer`
- `TaylorPathInductionHypotheses.orderJCoefficientCorrection_radialCorrection`
- `TaylorPathInductionHypotheses.orderJCoefficientCorrection_deformationFactor`
- `TaylorPathInductionHypotheses.rejectsOrderJRadialCorrection`
- `TaylorPathInductionHypotheses.correction_ne_zero_contradiction`
- `TaylorPathInductionHypotheses.corrections_vanish`
- `TaylorPathInductionHypotheses.correctionAt_eq_zero`
- `TaylorPathInductionHypotheses.kernel_eq_basePowerLaw`
- `TaylorPathInductionHypotheses.toGlobalBergmanPowerLaw`
- `TaylorPathInductionHypotheses.toGlobalBergmanPowerLaw_powerLaw`
- `TaylorPathInductionHypotheses.toGlobalBergmanPowerLaw_kernel_eq_powerLaw`
- `TaylorPathRigidityProofData`
- `TaylorPathRigidityProofData.forcing_eq_inputs`
- `TaylorPathRigidityProofData.boundaryTransferAt`
- `TaylorPathRigidityProofData.convolution_size_estimate`
- `TaylorPathRigidityProofData.forcing_convolution_size_estimate`
- `TaylorPathRigidityProofData.boundaryTransfer_valuesSeparate`
- `TaylorPathRigidityProofData.boundaryTransfer_isNonRadial`
- `TaylorPathRigidityProofData.orderJCoefficientCorrection`
- `TaylorPathRigidityProofData.orderJCoefficientCorrection_eq_inputs`
- `TaylorPathRigidityProofData.orderJCoefficientCorrection_eq_boundaryTransfer`
- `TaylorPathRigidityProofData.orderJCoefficientCorrection_radialCorrection`
- `TaylorPathRigidityProofData.orderJCoefficientCorrection_deformationFactor`
- `TaylorPathRigidityProofData.orderJCoefficientCorrection_isNonRadial`
- `TaylorPathRigidityProofData.corrections_vanish`
- `TaylorPathRigidityProofData.correctionAt_eq_zero`
- `TaylorPathRigidityProofData.kernel_eq_basePowerLaw`
- `TaylorPathRigidityProofData.toGlobalBergmanPowerLaw`
- `TaylorPathRigidityProofData.globalPowerLaw_powerLaw`
- `TaylorPathRigidityProofData.globalPowerLaw_exponent_ne_zero`
- `TaylorPathRigidityProofData.globalPowerLaw_modelKernel_hermitian`
- `TaylorPathRigidityProofData.globalPowerLaw_kernel_eq_powerLaw`
- `taylor_path_rigidity_proof_data`
- `taylor_path_rigidity_proof_data_inputs`
- `taylor_path_rigidity_proof_data_forcing`
- `taylor_path_rigidity_proof_data_globalPowerLaw`
- `taylor_path_rigidity_proof_data_globalPowerLaw_powerLaw`
- `taylor_path_rigidity_proof_data_toGlobalBergmanPowerLaw`
- `taylor_path_rigidity_proof_data_kernel_eq_basePowerLaw`
- `taylor_path_rigidity_proof_data_kernel_eq_powerLaw`
- `taylor_path_rigidity_proof_data_correctionAt_eq_zero`
- `taylor_path_rigidity_proof_data_kernel_hermitian`
- `global_radial_weight_rigidity`
- `taylor_path_global_bergman_rigidity`
