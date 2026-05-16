# Boundary Scalar-Obstruction Rigidity Claims

Source PDF: `../../source/companions/Boundary_Scalar_Obstruction_Rigidity-1.pdf`

Paper: Karl J. Kreder III, "Boundary Scalar-Obstruction Rigidity and the
Selection of the Bergman Power-Law Class", April 23, 2026.

## Role In The FPL Graph

This paper should own the boundary-contact part of the scalar obstruction story.
FPL should import its outputs when justifying the transition from scalar
boundary obstruction to the Bergman/power-law class.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | FPL Dependency |
| --- | --- | --- | --- | --- |
| BSO.2 | Definition: purely scalar boundary obstruction | Defines scalar-only boundary residue as radiality of every extracted boundary/contact residue with structured standard contact-volume normalization data | `StandardContactVolumeData`, `BoundaryContactVolumeNormalization`, `BoundaryContactResidue`, `PurelyScalarBoundaryObstruction` in `Drk.Papers.BoundaryScalarObstruction.Basic` | Supports FPL 4.1-5.2 and 7.1 |
| BSO.3 | Lemma: off-diagonal rigidity of deformation factor | Holomorphic boundary deformation with a separating two-axis comparison gives fiberwise nonconstancy and non-radial angular dependence through named two-axis and fiberwise witnesses | `BoundaryHolomorphicData`, `BoundaryDeformationFactor.TwoAxisBoundaryFrame.toNonRadialWitness`, `BoundaryDeformationFactor.FiberwiseNonconstantWitness.toIsNonRadial`, `HolomorphicBoundaryDeformation.fiberwiseNonconstantWitness`, `HolomorphicBoundaryDeformation.nonRadialWitness`, `HolomorphicBoundaryDeformation.isNonRadial`, `BoundaryDeformationFactor.offDiagonal_nonradial_of_witness` | Supports FPL 5.2 and 8.1 |
| BSO.4 | Lemma: radial factors preserve scalar contact residue, non-radial factors do not | Separates radial scalar rescaling from angular obstruction inside an actual contact residue | `radial_factor_preserves_scalar_contact`, `nonradial_factor_spoils_pure_scalarity` | Supports FPL 5.1-5.2 |
| BSO.5 | Theorem: boundary scalar-obstruction rigidity | Pure scalar contact residue plus explicit/formal boundary factorization forces boundary deformation factor constant | `BoundaryFactorizationFormula`, `BoundaryFactorizationData`, `BoundaryRigidityProofData`, `boundary_rigidity_proof_data`, `BoundaryRigidityProofData.rejectsNonRadialBoundaryDeformation`, `boundary_scalar_obstruction_rigidity` | Feeds FPL 3, 7.1, and 8.1 |
| BSO.6 | Corollary: boundary selection of the Bergman class | Scalar Bergman/contact boundary obstruction selects a packaged Bergman power-law model | `BoundaryPowerLawKernelData`, `BoundaryBergmanPowerLawModel`, `BoundaryRigidityProofData.boundaryModel_kernel_eq_powerLaw`, `BoundaryRigidityProofData.toBoundaryBergmanPowerLawClass`, `boundary_selection_of_bergman_model`, `boundary_selection_of_bergman_model_kernel_eq_powerLaw`, `boundary_selection_of_bergman_model_rejectsHolomorphicBoundaryDeformation`, `boundary_selection_of_bergman_class` | Feeds FPL 3 and 8.1 |

## Constructed Bridges

- `Drk.Papers.BoundaryScalarObstruction.AxisModel` instantiates BSO.3 on the
  concrete coordinate axes `e₁/e₂` in `ℂ²`, proves those axes lie in
  `ComplexUnitSphere 2`, packages the first-coordinate deformation as a
  holomorphic boundary deformation, and shows it separates the two
  equal-boundary-radius sphere axes.
- `BoundaryHolomorphicData` replaces the old raw holomorphic-on-boundary
  proposition with a certificate object tied to the actual boundary value
  function. The axis and off-diagonal product models now provide closed-form
  coordinate-profile certificates.
- `Drk.Papers.BoundaryScalarObstruction.Factorization` constructs canonical
  contact residues from deformation factors and contact-volume normalization
  data, supplies both explicit `BoundaryFactorizationFormula` objects and the
  corresponding `BoundaryFactorizationData`.
- `StandardContactVolumeData` replaces the old free-standing standard-volume
  proposition with a boundary carrier, density, positive total volume, and
  nonzero-total-volume theorem. Contact-volume normalizations now prove
  standardness by containing this data, and contact residues/power-law models
  expose the stored standard-volume data directly without reopening a
  `Nonempty` wrapper.
- `Drk.Papers.BoundaryScalarObstruction.OffDiagonal` records the paper-facing
  product formula `L_{z,w}(x) = leftProfile x * rightProfile x`, converts it to
  a deformation factor/contact residue, and instantiates it on the unit-sphere
  first-coordinate model.
- `Drk.Papers.BoundaryScalarObstruction.PowerLaw` records the closed-form
  complex-ball Bergman power-law kernel
  `K_gamma(z,w) = (1 - sum_i star z_i * w_i)^(-gamma)`, pulls it back along an
  identification of an abstract reproduction problem with a complex ball,
  proves the ball, pulled-back, and model kernels are Hermitian, exports the
  center-normalization point and unit kernel identities, and packages the result
  as a `BoundaryBergmanPowerLawModel`.  It now also provides the same package
  for the norm-compatible Euclidean complex ball based on mathlib's
  `EuclideanSpace Complex (Fin n)`.
- `BoundaryPowerLawKernelData` now packages the selected exponent, model
  kernel, nonzero exponent proof, and kernel equality used by BSO.6, so the
  rigidity hypotheses no longer carry those as separate loose fields.
- `BoundaryBergmanPowerLawModel` now projects directly to the proposition-level
  `BoundaryBergmanPowerLawClass`, so BSO.6 can route through the concrete
  selected model rather than rebuilding the `Nonempty` wrapper at the theorem
  site.
- FPL now has a data-carrying `HyperbolicBergmanClassData` route that projects
  to the older proposition-level class while retaining the concrete
  `boundary_selection_of_bergman_model` selected by BSO.6 definitionally.
- Scalar boundary-layer asymptotic data from SOR now produces a scalar
  contact-volume normalization and one-point contact residue through
  `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue`.
  BSO also owns the combined `BoundaryLayerContactResidueData` package, so FPL
  Section 5 can import the scalar residue, standard contact-volume witness,
  scalarity, standardness, and nonzero coefficient as one companion output.

## Export Candidates

- `RadialOn`
- `NonRadialWitness`
- `NonRadialWitness.not_radial`
- `BoundaryAngularData`
- `BoundaryAngularData.IsRadial`
- `BoundaryAngularData.HasNonRadialWitness`
- `BoundaryAngularData.hasNonRadialWitness_of_witness`
- `BoundaryAngularData.nonRadialWitness`
- `BoundaryAngularData.not_radial_of_witness`
- `PurelyScalarBoundaryObstruction`
- `PurelyScalarBoundaryObstruction.residue_scalar`
- `PurelyScalarBoundaryObstruction.noNonRadialResidue`
- `PurelyScalarBoundaryObstruction.deformationConstant_of_factorization`
- `StandardContactVolumeData`
- `StandardContactVolumeData.totalVolume_ne_zero`
- `BoundaryContactVolumeNormalization`
- `BoundaryContactVolumeNormalization.IsStandard`
- `BoundaryContactVolumeNormalization.isStandard`
- `BoundaryContactVolumeNormalization.storedStandardContactVolumeData`
- `BoundaryContactVolumeNormalization.storedStandardContactVolumeData_eq`
- `BoundaryContactVolumeNormalization.storedStandardContactVolumeData_totalVolume_ne_zero`
- `BoundaryContactVolumeNormalization.standardContactVolumeData`
- `BoundaryContactVolumeNormalization.coefficient_ne_zero'`
- `BoundaryContactResidue`
- `BoundaryContactResidue.IsScalar`
- `BoundaryContactResidue.HasNonRadialWitness`
- `BoundaryContactResidue.HasStandardContactVolume`
- `BoundaryContactResidue.hasNonRadialWitness_of_witness`
- `BoundaryContactResidue.hasStandardContactVolume`
- `BoundaryContactResidue.nonRadialWitness`
- `BoundaryContactResidue.storedStandardContactVolumeData`
- `BoundaryContactResidue.storedStandardContactVolumeData_totalVolume_ne_zero`
- `BoundaryContactResidue.standardContactVolumeData`
- `BoundaryContactResidue.contactVolume_coefficient_ne_zero`
- `BoundaryContactResidue.not_scalar_of_witness`
- `BoundaryDeformationFactor`
- `BoundaryDeformationFactor.IsRadial`
- `BoundaryDeformationFactor.IsNonRadial`
- `BoundaryDeformationFactor.isNonRadial_of_witness`
- `BoundaryDeformationFactor.not_radial_of_witness`
- `BoundaryDeformationFactor.nonRadialWitness`
- `BoundaryDeformationFactor.FiberwiseNonconstantWitness`
- `BoundaryDeformationFactor.FiberwiseNonconstantWitness.toNonRadialWitness`
- `BoundaryDeformationFactor.FiberwiseNonconstantWitness.toIsNonRadial`
- `BoundaryDeformationFactor.FiberwiseNonconstantWitness.not_radial`
- `BoundaryDeformationFactor.IsFiberwiseNonconstant`
- `BoundaryDeformationFactor.isFiberwiseNonconstant_of_witness`
- `BoundaryDeformationFactor.fiberwiseNonconstantWitness`
- `BoundaryDeformationFactor.not_radial_of_nonradial`
- `BoundaryDeformationFactor.TwoAxisBoundaryFrame`
- `BoundaryDeformationFactor.TwoAxisBoundaryFrame.ValuesSeparate`
- `BoundaryDeformationFactor.TwoAxisBoundaryFrame.toFiberwiseNonconstantWitness`
- `BoundaryDeformationFactor.TwoAxisBoundaryFrame.toNonRadialWitness`
- `BoundaryDeformationFactor.TwoAxisBoundaryFrame.isFiberwiseNonconstant_of_valuesSeparate`
- `BoundaryDeformationFactor.TwoAxisBoundaryFrame.isNonRadial_of_valuesSeparate`
- `BoundaryDeformationFactor.TwoAxisBoundaryFrame.not_radial_of_valuesSeparate`
- `BoundaryDeformationFactor.nonconstant_deformation_has_nonradial_witness`
- `BoundaryDeformationFactor.nonconstant_deformation_has_nonradial_witness_of_pair`
- `BoundaryDeformationFactor.isFiberwiseNonconstant_iff_isNonRadial`
- `BoundaryDeformationFactor.toBoundaryAngularData`
- `BoundaryDeformationFactor.offDiagonal_nonradial_of_witness`
- `BoundaryDeformationFactor.angular_witness_of_nonradial`
- `BoundaryHolomorphicData`
- `BoundaryHolomorphicData.IsHolomorphic`
- `BoundaryHolomorphicData.holomorphicCertificateData`
- `BoundaryHolomorphicData.holomorphic`
- `BoundaryHolomorphicData.storedHolomorphicCertificate`
- `HolomorphicBoundaryDeformation`
- `HolomorphicBoundaryDeformation.HolomorphicOnBoundary`
- `HolomorphicBoundaryDeformation.holomorphic_boundary_regular`
- `HolomorphicBoundaryDeformation.holomorphicCertificateData`
- `HolomorphicBoundaryDeformation.storedHolomorphicCertificate`
- `HolomorphicBoundaryDeformation.twoAxis_valuesSeparate`
- `HolomorphicBoundaryDeformation.fiberwiseNonconstantWitness`
- `HolomorphicBoundaryDeformation.nonRadialWitness`
- `HolomorphicBoundaryDeformation.nonRadialWitness_first`
- `HolomorphicBoundaryDeformation.nonRadialWitness_second`
- `HolomorphicBoundaryDeformation.nonRadialWitness_same_radius`
- `HolomorphicBoundaryDeformation.nonRadialWitness_value_ne`
- `HolomorphicBoundaryDeformation.isFiberwiseNonconstant`
- `HolomorphicBoundaryDeformation.isNonRadial`
- `HolomorphicBoundaryDeformation.not_radial`
- `complexCoordinateAxis`
- `complexCoordinateAxis_same`
- `complexCoordinateAxis_zero_ne_one`
- `complexCoordinateAxis_one_ne_zero`
- `complexCoordinateAxis_norm_eq_one`
- `complexUnitSphereAxis`
- `twoAxisBoundaryRadius`
- `firstCoordinateBoundaryDeformation`
- `firstCoordinateBoundaryDeformation.twoAxisFrame`
- `firstCoordinateBoundaryDeformation.valuesSeparate`
- `firstCoordinateBoundaryDeformation.isFiberwiseNonconstant`
- `firstCoordinateBoundaryDeformation.isNonRadial`
- `firstCoordinateBoundaryDeformation.not_radial`
- `twoAxisSphereBoundaryRadius`
- `sphereFirstCoordinateBoundaryDeformation`
- `sphereFirstCoordinateBoundaryDeformation.twoAxisFrame`
- `sphereFirstCoordinateBoundaryDeformation.valuesSeparate`
- `sphereFirstCoordinateBoundaryDeformation.isFiberwiseNonconstant`
- `sphereFirstCoordinateBoundaryDeformation.isNonRadial`
- `sphereFirstCoordinateBoundaryDeformation.not_radial`
- `sphereFirstCoordinateBoundaryDeformation.holomorphicDeformation`
- `sphereFirstCoordinateBoundaryDeformation.holomorphicDeformation_isFiberwiseNonconstant`
- `sphereFirstCoordinateBoundaryDeformation.holomorphicDeformation_isNonRadial`
- `sphereFirstCoordinateBoundaryDeformation.holomorphicDeformation_not_radial`
- `OffDiagonalBoundaryFactorFormula`
- `OffDiagonalBoundaryFactorFormula.value`
- `OffDiagonalBoundaryFactorFormula.toBoundaryDeformationFactor`
- `OffDiagonalBoundaryFactorFormula.TwoAxisFrame`
- `OffDiagonalBoundaryFactorFormula.TwoAxisFrame.ValuesSeparate`
- `OffDiagonalBoundaryFactorFormula.TwoAxisFrame.toBoundaryDeformationFrame`
- `OffDiagonalBoundaryFactorFormula.TwoAxisFrame.toNonRadialWitness`
- `OffDiagonalBoundaryFactorFormula.TwoAxisFrame.isFiberwiseNonconstant_of_valuesSeparate`
- `OffDiagonalBoundaryFactorFormula.TwoAxisFrame.isNonRadial_of_valuesSeparate`
- `OffDiagonalBoundaryFactorFormula.TwoAxisFrame.not_radial_of_valuesSeparate`
- `OffDiagonalBoundaryFactorFormula.toHolomorphicBoundaryDeformation`
- `OffDiagonalBoundaryFactorFormula.toHolomorphicBoundaryDeformation_isNonRadial`
- `OffDiagonalBoundaryFactorFormula.toContactResidue`
- `OffDiagonalBoundaryFactorFormula.contactFactorizationResidue`
- `OffDiagonalBoundaryFactorFormula.contactFactorizationResidue_angularData`
- `sphereFirstCoordinateOffDiagonalFormula`
- `sphereFirstCoordinateOffDiagonalFormula.twoAxisFrame`
- `sphereFirstCoordinateOffDiagonalFormula.valuesSeparate`
- `sphereFirstCoordinateOffDiagonalFormula.isFiberwiseNonconstant`
- `sphereFirstCoordinateOffDiagonalFormula.isNonRadial`
- `sphereFirstCoordinateOffDiagonalFormula.not_radial`
- `sphereFirstCoordinateOffDiagonalFormula.holomorphicDeformation`
- `sphereFirstCoordinateOffDiagonalFormula.holomorphicDeformation_isNonRadial`
- `sphereFirstCoordinateOffDiagonalFormula.holomorphicDeformation_not_radial`
- `BoundaryFactorizationData`
- `BoundaryFactorizationData.residue_has_nonradial_witness`
- `BoundaryFactorizationFormula`
- `BoundaryFactorizationFormula.residueOf`
- `BoundaryFactorizationFormula.toBoundaryFactorizationData`
- `BoundaryFactorizationFormula.residueOf_angularData`
- `BoundaryFactorizationFormula.residueOf_angularData_eq_deformation`
- `BoundaryDeformationFactor.toContactResidue`
- `BoundaryFactorizationData.ofContactVolumeNormalization`
- `BoundaryFactorizationFormula.ofContactVolumeNormalization`
- `BoundaryFactorizationFormula.ofContactVolumeNormalization_toData`
- `BoundaryFactorizationData.ofContactVolumeNormalization_residue_angularData`
- `BoundaryFactorizationData.ofContactVolumeNormalization_residue_has_nonradial_witness`
- `scalarBoundaryAngularData`
- `scalarBoundaryAngularData_isRadial`
- `scalarBoundaryContactResidue`
- `scalarBoundaryContactResidue_isScalar`
- `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toBoundaryContactVolumeNormalization`
- `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toBoundaryContactVolumeNormalization_isStandard`
- `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toBoundaryContactVolumeNormalization_coefficient_ne_zero`
- `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue`
- `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue_isScalar`
- `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue_coefficient`
- `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue_isStandard`
- `ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData.toScalarBoundaryContactResidue_coefficient_ne_zero`
- `BoundaryLayerContactResidueData`
- `BoundaryLayerContactResidueData.contactVolume`
- `BoundaryLayerContactResidueData.contactVolume_coefficient`
- `BoundaryLayerContactResidueData.contactVolume_standardContactVolume`
- `BoundaryLayerContactResidueData.contactVolume_isStandard`
- `BoundaryLayerContactResidueData.contactVolume_coefficient_ne_zero`
- `BoundaryLayerContactResidueData.contactResidue`
- `BoundaryLayerContactResidueData.contactResidue_contactVolume`
- `BoundaryLayerContactResidueData.contactResidue_isScalar`
- `BoundaryLayerContactResidueData.contactResidue_isStandard`
- `BoundaryLayerContactResidueData.contactResidue_coefficient`
- `BoundaryLayerContactResidueData.contactResidue_coefficient_ne_zero`
- `BoundaryLayerContactResidueData.contactResidue_noNonRadialWitness`
- `BoundaryLayerContactResidueData.contactResidue_standardContactVolume`
- `radial_factor_preserves_scalar_contact`
- `nonradial_factor_spoils_pure_scalarity`
- `BoundaryDeformationFactorConstant`
- `BoundaryDeformationFactorConstant.rejectsNonRadial`
- `BoundaryDeformationFactorConstant.contradiction`
- `BoundaryDeformationFactorConstant.rejectsHolomorphicBoundaryDeformation`
- `BoundaryPowerLawKernelData`
- `BoundaryPowerLawKernelData.exponent_ne_zero'`
- `BoundaryPowerLawKernelData.kernel_eq_powerLaw`
- `BoundaryBergmanPowerLawModel`
- `BoundaryBergmanPowerLawModel.has_contact_residue`
- `BoundaryBergmanPowerLawModel.exponent_ne_zero`
- `BoundaryBergmanPowerLawModel.kernel_eq_powerLaw`
- `BoundaryBergmanPowerLawModel.contactResidue_standard`
- `BoundaryBergmanPowerLawModel.standardContactResidue_standardContactVolumeData`
- `BoundaryBergmanPowerLawModel.standardContactResidue_standardContactVolumeData_totalVolume_ne_zero`
- `BoundaryBergmanPowerLawModel.standardContactResidue_coefficient_ne_zero`
- `BoundaryBergmanPowerLawModel.deformationConstant_holds`
- `BoundaryBergmanPowerLawModel.rejectsNonRadialBoundaryDeformation`
- `BoundaryBergmanPowerLawModel.rejectsHolomorphicBoundaryDeformation`
- `BoundaryBergmanPowerLawModel.toBoundaryBergmanPowerLawClass`
- `BoundaryBergmanPowerLawModel.toBoundaryBergmanPowerLawClassProp`
- `BoundaryRigidityProofData`
- `BoundaryRigidityProofData.scalarBoundary`
- `BoundaryRigidityProofData.contactResidue`
- `BoundaryRigidityProofData.contactResidue_standard`
- `BoundaryRigidityProofData.contactResidue_standardContactVolumeData`
- `BoundaryRigidityProofData.contactResidue_standardContactVolumeData_totalVolume_ne_zero`
- `BoundaryRigidityProofData.contactResidue_coefficient_ne_zero`
- `BoundaryRigidityProofData.factorization`
- `BoundaryRigidityProofData.boundaryModel_exponent_ne_zero`
- `BoundaryRigidityProofData.boundaryModel_powerLaw`
- `BoundaryRigidityProofData.boundaryModel_contactResidue`
- `BoundaryRigidityProofData.boundaryModel_contactResidue_standard`
- `BoundaryRigidityProofData.boundaryModel_standardContactResidue_standardContactVolumeData`
- `BoundaryRigidityProofData.boundaryModel_standardContactResidue_standardContactVolumeData_totalVolume_ne_zero`
- `BoundaryRigidityProofData.boundaryModel_standardContactResidue_coefficient_ne_zero`
- `BoundaryRigidityProofData.boundaryModel_deformationConstant`
- `BoundaryRigidityProofData.boundaryModel_kernel_eq_powerLaw`
- `BoundaryRigidityProofData.boundaryModel_rejectsNonRadialBoundaryDeformation`
- `BoundaryRigidityProofData.boundaryModel_rejectsHolomorphicBoundaryDeformation`
- `BoundaryRigidityProofData.rejectsNonRadialBoundaryDeformation`
- `BoundaryRigidityProofData.rejectsHolomorphicBoundaryDeformation`
- `BoundaryRigidityProofData.toBoundaryBergmanPowerLawClass`
- `boundary_rigidity_proof_data`
- `boundary_rigidity_proof_data_inputs`
- `boundary_rigidity_proof_data_deformationConstant`
- `boundary_rigidity_proof_data_boundaryModel`
- `boundary_rigidity_proof_data_boundaryModel_kernel_eq_powerLaw`
- `boundary_rigidity_proof_data_rejectsHolomorphicBoundaryDeformation`
- `boundary_rigidity_proof_data_toBoundaryBergmanPowerLawClass`
- `BoundaryBergmanPowerLawClass`
- `BoundaryBergmanPowerLawClass.model`
- `BoundaryBergmanPowerLawClass.exponent_ne_zero`
- `BoundaryBergmanPowerLawClass.kernel_eq_powerLaw`
- `BoundaryBergmanPowerLawClass.contactResidue_standard`
- `BoundaryBergmanPowerLawClass.deformationConstant`
- `BoundaryBergmanPowerLawClass.rejectsNonRadialBoundaryDeformation`
- `BoundaryBergmanPowerLawClass.rejectsHolomorphicBoundaryDeformation`
- `boundary_selection_of_bergman_model`
- `boundary_selection_of_bergman_model_powerLaw`
- `boundary_selection_of_bergman_model_contactResidue`
- `boundary_selection_of_bergman_model_contactResidue_standard`
- `boundary_selection_of_bergman_model_kernel_eq_powerLaw`
- `boundary_selection_of_bergman_model_rejectsNonRadialBoundaryDeformation`
- `boundary_selection_of_bergman_model_rejectsHolomorphicBoundaryDeformation`
- `complexBallHermitian`
- `complexBallHermitian_conj_symm`
- `complexBallHermitian_zero_left`
- `complexBallHermitian_zero_right`
- `complexBallBergmanPowerLawKernel`
- `complexBallBergmanPowerLawKernel_hermitian`
- `complexBallBergmanPowerLawKernel_zero_left`
- `complexBallBergmanPowerLawKernel_zero_right`
- `pulledBackComplexBallPowerLawKernel`
- `pulledBackComplexBallPowerLawKernel_hermitian`
- `ClosedFormBergmanPowerLawData`
- `ClosedFormBergmanPowerLawData.center`
- `ClosedFormBergmanPowerLawData.identify_center`
- `ClosedFormBergmanPowerLawData.modelKernel`
- `ClosedFormBergmanPowerLawData.kernel_eq_model`
- `ClosedFormBergmanPowerLawData.modelKernel_hermitian`
- `ClosedFormBergmanPowerLawData.kernel_hermitian`
- `ClosedFormBergmanPowerLawData.modelKernel_center_left`
- `ClosedFormBergmanPowerLawData.modelKernel_center_right`
- `ClosedFormBergmanPowerLawData.kernel_center_left`
- `ClosedFormBergmanPowerLawData.kernel_center_right`
- `ClosedFormBergmanPowerLawData.kernel_center_center`
- `ClosedFormBergmanPowerLawData.toBoundaryBergmanPowerLawModel`
- `ClosedFormBergmanPowerLawData.toBoundaryBergmanPowerLawClass`
- `complexEuclideanBallHermitian`
- `complexEuclideanBallHermitian_conj_symm`
- `complexEuclideanBallHermitian_diag_eq_norm_sq`
- `complexEuclideanBall_one_sub_diag_ne_zero`
- `complexEuclideanBallBergmanPowerLawKernel`
- `complexEuclideanBallBergmanPowerLawKernel_hermitian`
- `complexEuclideanBallBergmanPowerLawKernel_diag_eq_intrinsicRadius`
- `complexEuclideanBallBergmanPowerLawKernel_diag_denominator_ne_zero`
- `complexEuclideanBallBergmanPowerLawKernel_diag_ne_zero`
- `pulledBackComplexEuclideanBallPowerLawKernel`
- `pulledBackComplexEuclideanBallPowerLawKernel_hermitian`
- `pulledBackComplexEuclideanBallPowerLawKernel_diag_ne_zero`
- `ClosedFormEuclideanBergmanPowerLawData`
- `ClosedFormEuclideanBergmanPowerLawData.center`
- `ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model`
- `ClosedFormEuclideanBergmanPowerLawData.modelKernel_hermitian`
- `ClosedFormEuclideanBergmanPowerLawData.kernel_hermitian`
- `ClosedFormEuclideanBergmanPowerLawData.modelKernel_diag_ne_zero`
- `ClosedFormEuclideanBergmanPowerLawData.modelKernel_diag_eq`
- `ClosedFormEuclideanBergmanPowerLawData.modelKernel_diag_eq_intrinsicRadius`
- `ClosedFormEuclideanBergmanPowerLawData.kernel_diag_ne_zero`
- `ClosedFormEuclideanBergmanPowerLawData.kernel_diag_eq_closedForm`
- `ClosedFormEuclideanBergmanPowerLawData.kernel_diag_eq_intrinsicRadius`
- `ClosedFormEuclideanBergmanPowerLawData.kernel_center_center`
- `ClosedFormEuclideanBergmanPowerLawData.toBoundaryBergmanPowerLawModel`
- `ClosedFormEuclideanBergmanPowerLawData.toBoundaryBergmanPowerLawClass`
- `BoundaryRigidityHypotheses`
- `boundary_scalar_obstruction_rigidity`
- `boundary_selection_of_bergman_model`
- `boundary_selection_of_bergman_class`
- `boundary_selection_old_interface`
