# Scalar-Obstruction Rigidity Claims

Source PDF: `../../source/companions/Rigidity_of_Berman-1.pdf`

Paper: Karl J. Kreder III, "Scalar-Obstruction Rigidity and the Selection of
the Hyperbolic Bergman Class: A perturbative note", April 21, 2026.

Note: the source filename is `Rigidity_of_Berman-1.pdf`, but the paper title
uses "Bergman". Treat the filename as historical unless the citation source says
otherwise.

## Role In The FPL Graph

This paper should own local perturbative rigidity near the Bergman branch. FPL
should import its scalar-obstruction rigidity theorem rather than encoding local
monomial perturbation calculations directly in the FPL namespace.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | FPL Dependency |
| --- | --- | --- | --- | --- |
| SOR.2 | Proposition: radial trace term has first-order nontrivial boundary behavior | Computes leading boundary behavior of monomial trace term | `radial_trace_boundary_data`, `radial_trace_boundary_data_leadingCoefficient`, `RadialTraceBoundaryData.toRadialTraceBoundaryAsymptotic` in `Drk.Papers.ScalarObstructionRigidity.Basic` | algebraic nonvanishing proof from `m ≥ 1` and `n > 1`, with the retained leading coefficient exposed definitionally |
| SOR.3 | Lemma: cutoff moment ratio tends to spherical average | Converts radial cutoff moments to boundary average | `cutoff_moment_data`, `cutoff_moment_data_totalMomentCoefficient`, `cutoff_moment_data_coordinateMomentCoefficient`, `cutoff_moment_data_sphericalAverageCoefficient`, `cutoff_moment_data_cleared_spherical_average`, `CutoffMomentData.toCutoffMomentSphericalAverage` in `Drk.Papers.ScalarObstructionRigidity.SphericalAverage` and `Basic` | paper uses boundary-layer dominance; formal route is `BoundaryLayerCutoffMomentData` plus angular `μ.toSphere` average, with finite coefficient witnesses retained |
| SOR.4 | Proposition: monomial modes `m ≥ 2` have nonconstant first variation | Shows higher monomial perturbations destroy scalar-only closure | `higher_mode_mixed_coefficient_data`, `higher_mode_mixed_coefficient_data_coefficient`, `higher_monomial_nonconstant_data`, `higher_monomial_nonconstant_data_mixedCoefficient`, `higher_monomial_nonconstant`, `MixedCoefficientData.toHigherModeMixedCoefficients`, `NonconstantFirstVariationData.toNonconstantFirstVariation` in `Drk.Papers.ScalarObstructionRigidity.Basic` | proved from internal higher mixed-coefficient witnesses, with direct data route avoiding a proposition re-extraction |
| SOR.5 | Proposition: linear monomial mode has nonconstant first variation | Handles the special `m = 1` perturbation | `linear_mode_mixed_coefficient_data`, `linear_mode_mixed_coefficient_data_coefficient`, `linear_monomial_nonconstant_data`, `linear_monomial_nonconstant_data_mixedCoefficient`, `linear_monomial_nonconstant`, `MixedCoefficientData.toLinearModeMixedCoefficient`, `NonconstantFirstVariationData.toNonconstantFirstVariation` in `Drk.Papers.ScalarObstructionRigidity.Basic` | proved from internal linear mixed-coefficient witness, with direct data route avoiding a proposition re-extraction |
| SOR.6 | Theorem: monomial rigidity | Every nontrivial monomial perturbation destroys scalar-only closure at first order | `MonomialPerturbationRigidityData`, `monomial_scalar_obstruction_rigidity_data`, `MonomialRigidityProofData`, `monomial_rigidity_proof_data`, `MonomialRigidityProofData.toMonomialPerturbationRigidity`, `monomial_scalar_obstruction_rigidity` in `Drk.Papers.ScalarObstructionRigidity.Basic` | Feeds FPL 3 and 8.1 with a data-carrying route that retains concrete modewise first-variation witnesses and the whole SOR.2-SOR.6 proof route from common inputs |
| SOR.7 | Corollary: local scalar-obstruction rigidity | Constant first variation forces perturbation function constant | `MonomialPerturbationRigidityData.rejectsConstantFirstVariationAtLowestMode`, `MonomialPerturbationRigidityData.toLocalScalarObstructionRigidity`, `MonomialRigidityProofData.rejectsConstantFirstVariationAtLowestMode`, `MonomialRigidityProofData.toLocalScalarObstructionRigidity`, `local_scalar_obstruction_rigidity`, `local_scalar_obstruction_rigidity_of_data` in `Drk.Papers.ScalarObstructionRigidity.Basic` | Feeds FPL 3, 7.1, and 8.1 through a direct data route from the stored first-variation witness at the perturbation's lowest mode |

## Export Candidates

- `CutoffObstructionMeasure`
- `CutoffObstructionMeasure.normalized_cleared_defect_tendsto_zero`
- `CutoffObstructionMeasure.cleared_defect_div_normalizer_tendsto_zero`
- `RadialTraceTerm`
- `RadialTraceTerm.leadingCoefficient_ne_zero`
- `ScalarClosureFirstVariation`
- `ScalarClosureFirstVariation.data`
- `ScalarClosureFirstVariation.mixedCoefficient_ne_zero`
- `ScalarClosureFirstVariation.nonconstant`
- `MonomialPerturbation`
- `LocalScalarObstructionRigidity`
- `RadialTraceBoundaryData`
- `RadialTraceBoundaryData.toRadialTraceBoundaryAsymptotic`
- `CutoffMomentData`
- `CutoffMomentData.toCutoffMomentSphericalAverage`
- `BergmanBranchDimensionData`
- `SphericalMomentSystem`
- `IntegralSphericalMomentData`
- `SymmetricIntegralSphericalMomentData`
- `ComplexBoundarySphere`
- `complexBoundarySphereMeasure`
- `complexSphereCoordinateMoment`
- `complexSphereTotalMoment`
- `ComplexSphereContactMomentData`
- `BoundaryLayerCutoffMomentData`
- `BoundaryLayerScalarAsymptoticData`
- `singularPowerCutoffNormalizer`
- `singularPowerCutoffCoefficient`
- `singularPowerCutoff.density`
- `singularPowerCutoff.epsilon`
- `SeparatedBoundaryLayerCutoffData`
- `RadialTraceBoundaryAsymptotic.data`
- `RadialTraceBoundaryAsymptotic.leadingCoefficient_ne_zero`
- `NonconstantFirstVariation`
- `NonconstantFirstVariationData.toNonconstantFirstVariation`
- `NonconstantFirstVariation.data`
- `NonconstantFirstVariation.mixedCoefficient_ne_zero`
- `MixedCoefficientData`
- `MixedCoefficientData.toNonconstantFirstVariation`
- `MixedCoefficientData.toNonconstantFirstVariationData`
- `MixedCoefficientData.toLinearModeMixedCoefficient`
- `MixedCoefficientData.toHigherModeMixedCoefficients`
- `CutoffMomentSphericalAverage.data`
- `CutoffMomentSphericalAverage.cleared_spherical_average`
- `MonomialRigidityInputs`
- `MonomialRigidityProofData`
- `MonomialRigidityProofData.radialTraceData_leadingCoefficient`
- `MonomialRigidityProofData.radialTraceData_leadingCoefficient_ne_zero`
- `MonomialRigidityProofData.cutoffMomentData_totalMomentCoefficient_ne_zero`
- `MonomialRigidityProofData.cutoffMomentData_coordinateMomentCoefficient_ne_zero`
- `MonomialRigidityProofData.cutoffMomentData_sphericalAverageCoefficient_ne_zero`
- `MonomialRigidityProofData.cutoffMomentData_cleared_spherical_average`
- `MonomialRigidityProofData.linearMixedCoefficientData_coefficient`
- `MonomialRigidityProofData.linearMixedCoefficientData_coefficient_ne_zero`
- `MonomialRigidityProofData.higherMixedCoefficientData_coefficient`
- `MonomialRigidityProofData.higherMixedCoefficientData_coefficient_ne_zero`
- `MonomialRigidityProofData.linearNonconstantData_mixedCoefficient`
- `MonomialRigidityProofData.linearNonconstantData_mixedCoefficient_ne_zero`
- `MonomialRigidityProofData.higherNonconstantData_mixedCoefficient`
- `MonomialRigidityProofData.higherNonconstantData_mixedCoefficient_ne_zero`
- `MonomialRigidityProofData.monomialRigidityData_mixedCoefficient_ne_zero`
- `MonomialRigidityProofData.monomialRigidityData_nonconstantAt`
- `MonomialRigidityProofData.monomialRigidityData_eq_inputs`
- `MonomialRigidityProofData.monomialRigidityData_nonconstantData_one`
- `MonomialRigidityProofData.monomialRigidityData_nonconstantData_higher`
- `MonomialRigidityProofData.monomialRigidityData_linear_mixedCoefficient`
- `MonomialRigidityProofData.monomialRigidityData_higher_mixedCoefficient`
- `MonomialRigidityProofData.toMonomialPerturbationRigidity`
- `MonomialRigidityProofData.rejectsConstantFirstVariationAtLowestMode`
- `MonomialRigidityProofData.toLocalScalarObstructionRigidity`
- `MonomialPerturbationRigidityData`
- `MonomialPerturbationRigidityData.toMonomialPerturbationRigidity`
- `MonomialPerturbationRigidityData.nonconstantAt`
- `MonomialPerturbationRigidityData.mixedCoefficient_ne_zero`
- `MonomialPerturbationRigidityData.toLocalScalarObstructionRigidity`
- `MonomialPerturbationRigidityData.rejectsConstantFirstVariationAtLowestMode`
- `NontrivialHolomorphicPerturbation`
- `MonomialPerturbationRigidity.nonconstantAt`
- `MonomialPerturbationRigidity.rejectsConstantFirstVariationAtLowestMode`
- `MonomialPerturbationRigidity.toLocalScalarObstructionRigidity`
- `LocalScalarObstructionRigidity.rejectsConstantFirstVariation`
- `LocalScalarObstructionRigidity.contradiction`
- `linearMixedCoefficient_ne_zero`
- `higherMixedCoefficient_ne_zero`
- `radial_trace_boundary_data`
- `radial_trace_boundary_data_leadingCoefficient`
- `cutoff_moment_data`
- `cutoff_moment_data_totalMomentCoefficient`
- `cutoff_moment_data_coordinateMomentCoefficient`
- `cutoff_moment_data_sphericalAverageCoefficient`
- `cutoff_moment_data_cleared_spherical_average`
- `linear_mode_mixed_coefficient_data`
- `linear_mode_mixed_coefficient_data_coefficient`
- `higher_mode_mixed_coefficient_data`
- `higher_mode_mixed_coefficient_data_coefficient`
- `nonconstant_first_variation_data_of_mixed_coefficient`
- `nonconstant_first_variation_of_mixed_coefficient_data`
- `linear_monomial_nonconstant_data`
- `linear_monomial_nonconstant_data_mixedCoefficient`
- `higher_monomial_nonconstant_data`
- `higher_monomial_nonconstant_data_mixedCoefficient`
- `monomial_scalar_obstruction_rigidity_data`
- `monomial_scalar_obstruction_rigidity_data_nonconstantAt`
- `monomial_rigidity_proof_data`
- `monomial_rigidity_proof_data_inputs`
- `monomial_rigidity_proof_data_monomialRigidityData`
- `monomial_rigidity_proof_data_toMonomialPerturbationRigidity`
- `monomial_rigidity_proof_data_rejectsConstantFirstVariationAtLowestMode`
- `monomial_rigidity_proof_data_toLocalScalarObstructionRigidity`
- `local_scalar_obstruction_rigidity_of_data`
- `LinearModeMixedCoefficient.data`
- `LinearModeMixedCoefficient.coefficient_ne_zero`
- `LinearModeMixedCoefficient.nonconstant`
- `HigherModeMixedCoefficients.data`
- `HigherModeMixedCoefficients.coefficient_ne_zero`
- `HigherModeMixedCoefficients.nonconstant`
- `LinearModeNonconstant.nonconstant`
- `LinearModeNonconstant.data`
- `LinearModeNonconstant.mixedCoefficient_ne_zero`
- `HigherModeNonconstant.nonconstantAt`
- `HigherModeNonconstant.data`
- `HigherModeNonconstant.mixedCoefficient_ne_zero`
- `linear_mode_mixed_coefficient`
- `higher_mode_mixed_coefficients`
- `radialTraceLeadingCoefficient_ne_zero`
- `sphericalAverageCoefficient_ne_zero`
- `cutoffMoment_cleared_spherical_average`
- `SphericalMomentSystem.cleared_coordinate_average`
- `IntegralSphericalMomentData.cleared_coordinate_average`
- `SymmetricIntegralSphericalMomentData.coordinate_integral_eq`
- `SymmetricIntegralSphericalMomentData.cleared_coordinate_average`
- `coordinatePermutationSphereMap`
- `coordinatePermutationSphereMeasurableEquiv`
- `coordinateSwapSphereMeasurableEquiv`
- `coordinateSwapSphere_coordinateMoment`
- `ComplexSphereContactMomentData.coordinate_integral_eq`
- `ComplexSphereContactMomentData.cleared_coordinate_average`
- `ComplexSphereContactMomentData.ofCoordinateSwapMeasurePreserving`
- `BoundaryLayerCutoffMomentData.normalized_cleared_defect_tendsto_zero`
- `BoundaryLayerCutoffMomentData.cleared_defect_div_normalizer_tendsto_zero`
- `BoundaryLayerScalarAsymptoticData.radial_boundary_tendsto`
- `BoundaryLayerScalarAsymptoticData.toSeparatedBoundaryLayerCutoffData`
- `BoundaryLayerScalarAsymptoticData.toSeparatedBoundaryLayerCutoffData_radialCoefficient`
- `BoundaryLayerScalarAsymptoticData.toSeparatedBoundaryLayerCutoffData_normalizer`
- `BoundaryLayerScalarAsymptoticData.toSeparatedBoundaryLayerCutoffData_boundaryCoefficient`
- `BoundaryLayerScalarAsymptoticData.toSeparatedBoundaryLayerCutoffData_boundaryCoefficient_ne_zero`
- `BoundaryLayerScalarAsymptoticData.toBoundaryLayerCutoffMomentData`
- `BoundaryLayerScalarAsymptoticData.toBoundaryLayerCutoffMomentData_cutoffCoordinateMoment`
- `BoundaryLayerScalarAsymptoticData.toBoundaryLayerCutoffMomentData_cutoffTotalMoment`
- `BoundaryLayerScalarAsymptoticData.toBoundaryLayerCutoffMomentData_normalizer`
- `BoundaryLayerScalarAsymptoticData.toBoundaryLayerCutoffMomentData_boundaryCoefficient`
- `BoundaryLayerScalarAsymptoticData.toBoundaryLayerCutoffMomentData_boundaryCoefficient_ne_zero`
- `BoundaryLayerScalarAsymptoticData.normalized_cleared_defect_tendsto_zero`
- `BoundaryLayerScalarAsymptoticData.cleared_defect_div_normalizer_tendsto_zero`
- `singularPowerCutoff.constant_isLittleO_normalizer`
- `singularPowerCutoff.intervalIntegral_density_eq`
- `singularPowerCutoff.coefficient_eq_intervalIntegral`
- `singularPowerCutoff.toBoundaryLayerScalarAsymptoticData`
- `singularPowerCutoff.radial_boundary_tendsto`
- `SeparatedBoundaryLayerCutoffData.toBoundaryLayerCutoffMomentData`
- `SeparatedBoundaryLayerCutoffData.toBoundaryLayerCutoffMomentData_cutoffCoordinateMoment`
- `SeparatedBoundaryLayerCutoffData.toBoundaryLayerCutoffMomentData_cutoffTotalMoment`
- `SeparatedBoundaryLayerCutoffData.toBoundaryLayerCutoffMomentData_normalizer`
- `SeparatedBoundaryLayerCutoffData.toBoundaryLayerCutoffMomentData_boundaryCoefficient`
- `SeparatedBoundaryLayerCutoffData.toBoundaryLayerCutoffMomentData_boundaryCoefficient_ne_zero`
- `SeparatedBoundaryLayerCutoffData.normalized_cleared_defect_tendsto_zero`
- `SeparatedBoundaryLayerCutoffData.cleared_defect_div_normalizer_tendsto_zero`
- `radial_trace_boundary_asymptotic`
- `cutoff_moment_spherical_average`
- `linear_mode_nonconstant`
- `higher_mode_nonconstant`
- `MonomialPerturbationRigidity.linearModeNonconstant`
- `MonomialPerturbationRigidity.higherModeNonconstant`
- `monomial_scalar_obstruction_rigidity`
- `local_scalar_obstruction_rigidity`

## Mathlib Hooks

## Paper Check

The extracted text of Lemma 3 defines the cutoff obstruction measure as a
singular boundary cutoff of the form `(1 - rho)^-(n+1)` times a cutoff near the
boundary.  Its proof says the obstruction is "boundary-dominated" and the ratio
tends to the spherical average because, at each fixed boundary radius, the
average of `|z_1|^2` on the sphere is `1/n`.  This is a boundary-layer
asymptotic argument, not an ordinary fixed-measure dominated-convergence
argument.

- `MeasurePreserving.integral_comp'` proves equality of Bochner integrals after
  precomposition by a measure-preserving measurable equivalence.
- `Measure.toSphere` in `Mathlib.MeasureTheory.Constructions.HaarToSphere`
  defines the finite measure on the unit sphere induced by an additive Haar
  measure.  The SOR.3 layer now exposes this as `complexBoundarySphereMeasure`.
- The coordinate-symmetry map itself is no longer abstract:
  `coordinateSwapSphereMeasurableEquiv` is the canonical coordinate swap on the
  complex boundary sphere, and `coordinateSwapSphere_coordinateMoment` proves
  pointwise that it transports the `j`th coordinate-square moment to the `i`th
  one.  For any identical-factor ambient product measure,
  `coordinateSwapSphere_productMeasure_measurePreserving` proves that these
  canonical swaps preserve the induced product `toSphere` boundary measure;
  `ofProductMeasureCoordinateSwaps` now builds `ComplexSphereContactMomentData`
  from coordinate integrability alone.
- `Measure.toSphere_apply'` supplies the sphere-cone measure identity used to
  transfer ambient coordinate symmetries to the boundary sphere; the separated
  radial factor is recorded explicitly in `SeparatedBoundaryLayerCutoffData`.
- `BoundaryLayerCutoffMomentData` captures the actual Lemma 3 mechanism:
  coordinate and total cutoff moments may diverge, but after division by a
  common boundary-layer blow-up scale their leading terms are the corresponding
  angular sphere/contact moments times the same nonzero coefficient.
- `BoundaryLayerScalarAsymptoticData` supplies the scalar asymptotic in the
  form needed after polar decomposition: the radial coefficient is eventually
  `boundaryCoefficient * normalizer + remainder`, with
  `remainder = o(normalizer)`.
- `singularPowerCutoff.toBoundaryLayerScalarAsymptoticData` proves this
  expansion for the closed-form one-dimensional model
  `C * integral_epsilon^1 t^(-d-1) dt = (C / d) * (epsilon^(-d) - 1)`,
  represented along the sequence `epsilon = 1 / k`.
- `singularPowerCutoff.intervalIntegral_density_eq` connects the closed-form
  model to `intervalIntegral` by FTC for the real density `t^(-d-1)`;
  `singularPowerCutoff.coefficient_eq_intervalIntegral` then lifts it to the
  complex scalar coefficient.
- `SeparatedBoundaryLayerCutoffData` records the post-polar factorization of
  that statement, while the explicit one-dimensional singular cutoff supplies
  the scalar boundary-layer expansion used by the FPL scalar-obstruction bridge.
- `NonconstantFirstVariation` is now witnessed by an explicit nonzero mixed
  coefficient, so the monomial rigidity step no longer uses a vacuous truth
  proposition for nonconstancy.
- `NontrivialHolomorphicPerturbation` now records both the lowest nonzero
  monomial mode and the corresponding nonzero coefficient, so SOR.7 no longer
  treats "nontrivial" as a mode-index marker alone.
