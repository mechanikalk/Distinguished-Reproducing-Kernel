# Text Update Audit: Lean-Aligned Paper Revisions

This audit records the prose changes needed in the original Fixed Point Law
paper and the three companion papers so that the text matches the current Lean
formalization. The Lean development is stricter and more explicit than the
PDFs: most updates are not mathematical reversals, but replacements of informal
arguments with the data packages that are now actually proved and exported.

## Scope

Reviewed sources:

- `papers/no-free-parameters/pdf/No_Free_Parameters-19.pdf`
- `papers/no-free-parameters/tex/no-free-parameters.tex`
- `papers/boundary-scalar-obstruction-rigidity/pdf/Boundary_Scalar_Obstruction_Rigidity-1.pdf`
- `papers/scalar-obstruction-rigidity/pdf/Rigidity_of_Berman-1.pdf`
- `papers/global-bergman-rigidity/pdf/Global_Bergman_Rigidity-1.pdf`
- Lean files under `Drk/Papers`, `Drk/Papers/NoFreeParameters`, and
  `Drk/Upstream`

The current TeX file is a transcription scaffold, not the full paper source.
It already uses the corrected exact-closure notation. The original FPL PDF and
the companion PDFs are the texts that need substantive revision.

## Highest-Priority Global Edits

1. Replace every scalar-looking primitive equation
   `T_K(Sigma) = K` with the pair-valued exact-closure equation
   `T_K(Sigma) = (K, Sigma')`, together with `K subsetneq Sigma'`.
   The maintained kernel is preserved inside the closed state, but it does not
   exhaust the closed state.

2. Distinguish the full paper-facing state transform from the kernel-component
   closure map. In Lean, `ExactClosedState.stateClosure` is the full
   `T_K(Sigma)` transform, while `P.Closure P.Kernel` tracks only the maintained
   kernel component used in scalar and projective closure arguments.

3. Replace informal proof language such as "the obstruction is scalar" or
   "the boundary term is standard contact volume" with the explicit data
   packages used in Lean. The formal route is now data-carrying throughout:
   scalar asymptotic data, contact-volume data, boundary rigidity data, global
   topology data, and final selection data.

4. Tighten the normalized-overlap claims. The PDF should not suggest that the
   left-normalized closed-form overlap by itself proves diagonal coincidence.
   Lean separates the left-normalized guardrail from the balanced denominator
   route and stores the exact-coincidence criterion explicitly.

5. Reframe global classification language. The Lean proof currently imports
   global completeness, simple connectedness, and ball-domain identification as
   `GlobalCH2TopologyData`; it does not derive the whole global analytic
   classification from scratch inside FPL.

## Fixed Point Law Paper

### Abstract, Section 1, Figure 1, Section 7.2, Section 8.2, Section 13, Conclusion

Current PDF issue:

- The original paper repeatedly states the primitive law as `T_K(Sigma) = K`.
- The abstract also has the typo "Distinguished Reproducing Kernal".

Lean-aligned revision:

- State the primitive law as:
  `T_K(Sigma) = (K, Sigma')` with `K subsetneq Sigma'`.
- Add the explanatory sentence:
  exact closure preserves the maintained kernel component inside a richer
  closed state; it does not identify the maintained kernel with the whole
  closed state.
- Keep the failed projective case as `T_K = cK`, `c != 1`, but identify this as
  a scalar/projective collapse of the kernel component, not the whole state
  transform.

Lean evidence:

- `ExactClosedState`
- `exactClosedState`
- `ExactClosedState.stateClosure_inputState_eq_kernel_closedState`
- `ExactClosedState.closureOutput_eq_kernel_closedState`
- `ExactClosedState.kernelSubstate_ssubset_closedState`
- `ExactFixedPoint.data_closureOutput_eq_kernel_closedState_and_kernelProperSubstate`
- `NonProjectiveExact.exactFixedPoint`
- `NonProjectiveExact.not_projectivelyClosed`

### Section 2.3: Exact Normalized Coincidence

Current PDF issue:

- The prose reads as if normalized coincidence follows directly from the basic
  normalized-overlap formula.

Lean-aligned revision:

- State two layers separately:
  the diagonal normalization value is automatic, but exact off-diagonal
  exclusion requires an exact-coincidence hypothesis.
- For the closed-form Euclidean ball route, use the balanced denominator
  package when the intended overlap is two-sided. The left-normalized
  center-row guardrail should be mentioned only as a warning, not as the proof
  of diagonal coincidence.

Lean evidence:

- `KernelNormalizedOverlapData`
- `BalancedKernelNormalizedOverlapData`
- `KernelNormalizedCoincidenceData`
- `BalancedKernelNormalizedCoincidenceData`
- `ClosedFormEuclideanBalancedNormalizedCoincidenceData`
- `BalancedKernelNormalizedCoincidenceData.toExactNormalizedCoincidenceData`
- `ExactNormalizedCoincidenceData.normalized_coincidence_iff_diagonal`
- `ExactNormalizedCoincidenceData.offDiagonal_ne_diagonalValue`

### Section 2.5: Euler Cancellation

Current PDF issue:

- The cancellation statement is phrased as a broad structural fact about phase
  and contrast.

Lean-aligned revision:

- State it as cancellation inside a stored phase/contrast-compatible overlap
  package. The proof consumes compatibility data rather than discovering that
  compatibility from the informal formula.

Lean evidence:

- `PhaseContrastOverlapData`
- `KernelPhaseContrastOverlapData`
- `EulerCancellationData`
- `euler_cancellation_from_kernel_phase_contrast`

### Section 4: Scalar Obstruction Integral

Current PDF issue:

- Propositions 4.1-4.3 describe divergence and residue directly at the level of
  an informal integral.

Lean-aligned revision:

- Route Section 4 through a boundary-layer asymptotic package imported from the
  Scalar-Obstruction Rigidity companion. The text should say that the divergent
  integral is represented formally by a normalized coefficient tending to a
  nonzero boundary residue.
- Mention the one-dimensional singular cutoff constructor as the concrete
  formal example.

Lean evidence:

- `ScalarObstructionIntegralData`
- `ScalarObstructionIntegralData.integral_defining_TK_diverges`
- `ScalarObstructionIntegralData.asymptotic_scalar_divergence`
- `ScalarObstructionIntegralData.scalar_residue_ne_zero`
- `scalarObstructionIntegralDataOfSingularPowerCutoff`

### Section 5: Boundary/Contact Residue

Current PDF issue:

- The boundary/contact integral is described directly as contact volume.

Lean-aligned revision:

- State that FPL Section 5 consumes a `ContactResidueData` bridge whose fields
  are the scalar boundary-layer asymptotic and the standard contact-volume
  normalization data from the boundary companion paper.

Lean evidence:

- `ContactResidueData`
- `BoundaryScalarObstruction.StandardContactVolumeData`
- `BoundaryScalarObstruction.BoundaryLayerContactResidueData`
- `ContactResidueData.boundary_contact_integral_identity`
- `ContactResidueData.contactVolume_isStandard`

### Section 6: Intrinsic Radial Form

Current PDF issue:

- The text tends to compress the ball-kernel form into radial language.

Lean-aligned revision:

- Separate the off-diagonal complex Hermitian-contrast form from the diagonal
  intrinsic-radius form. The Bergman kernel is a complex contrast-ball form
  off diagonal, and only its diagonal restriction is purely radial.

Lean evidence:

- `ComplexContrastBallKernelForm`
- `euclideanBergmanPowerLawComplexContrastBallForm`
- `DiagonalRadialBallKernelForm`
- `euclideanBergmanPowerLawDiagonalRadialBallForm`
- `IntrinsicRadialForm`
- `ComplexIntrinsicRadialForm`
- `DiagonalIntrinsicRadialForm`

### Sections 7 and 8: Unified Normalization and Channel Selection

Current PDF issue:

- The text says exactness collapses independent scalar channels, but it does
  not name the exact data route now used in Lean.

Lean-aligned revision:

- State the residual scalar closure and exact-normalization steps as structured
  packages:
  `ResidualScalarClosureData`, `UnifiedExactNormalizationData`, and
  `SelectionHypothesesData`.
- Make clear that the same exact closed-state witness is threaded through the
  normalization and selection stages.

Lean evidence:

- `ResidualScalarClosureData`
- `UnifiedExactNormalizationData`
- `SelectionHypothesesData`
- `SelectionHypothesesData.closureOutput_eq_kernel_closedState`
- `SelectionHypothesesData.closureOutput_eq_kernel_closedState_and_kernelProperSubstate`

### Sections 8.4-9.1: Exterior Absorption and Dimension Forcing

Current PDF issue:

- The exterior-algebra argument is described informally as a wedge/top-degree
  absorption constraint.

Lean-aligned revision:

- State the theorem through the section-absorption form, boundary contact
  compatibility, and rank-one exterior nilpotence packages. The arithmetic
  conclusion is exactly the Lean theorem that `n - 1 = 1` forces `n = 2`.

Lean evidence:

- `SectionAbsorptionForm`
- `RankOneExteriorData`
- `ExteriorAbsorptionData`
- `SingleChannelExteriorAbsorptionData`
- `SingleChannelExteriorAbsorption`
- `dimension_forcing`
- `nat_eq_two_of_sub_one_eq_one`

### Sections 10 and 11: Curvature, Raw Kernel Diagonal, and Potential

Current PDF issue:

- The geometric statements are sound as prose, but the formalization now
  routes them through upstream kernel and potential primitives.

Lean-aligned revision:

- Add a note that the kernel/potential layer uses reusable primitives for
  Hermitian kernels, Bergman kernels, Kahler potentials, and the complex unit
  ball. This makes clear which parts are intended as upstreamable mathematics
  rather than paper-specific steps.

Lean evidence:

- `Drk.Upstream.Geometry.HermitianKernel`
- `Drk.Upstream.Geometry.BergmanKernel`
- `Drk.Upstream.Geometry.KahlerPotential`
- `Drk.Upstream.Analysis.Complex.UnitBall`
- `ReproductionGeometry.ofBergmanKernel`
- `SectionAbsorptionForm.ofBergmanKernel_potential_eq_log_kernel_diagonal`

### Section 12: Global Normalized Domain

Current PDF issue:

- The PDF gives direct informal proofs of completeness, ball identification,
  and simple connectedness.

Lean-aligned revision:

- Say that these are imported as global topology/domain data from the Global
  Bergman Rigidity layer. The FPL theorem consumes that package and transports
  its witnesses into the canonical `CH^2` output.

Lean evidence:

- `GlobalBergmanRigidity.CompleteGlobalModel`
- `GlobalBergmanRigidity.SimplyConnectedGlobalModel`
- `GlobalBergmanRigidity.NormalizedBallModel`
- `GlobalBergmanRigidity.GlobalCH2TopologyData`
- `GlobalCH2IdentificationData`
- `CanonicalCH2NormalizationData`
- `SelectionFromLadderData.normalizedDomainIsBall`
- `SelectionFromLadderData.simplyConnected`

### Section 13: Final Theorem

Current PDF issue:

- The final theorem should no longer look as if FPL alone proves every analytic
  and global ingredient directly from the primitive equation.

Lean-aligned revision:

- State the final theorem as a composition theorem: given exact closed-state
  data, scalar/contact obstruction data, boundary rigidity data, scalar
  rigidity data, global topology data, Taylor-path rigidity data, and exterior
  absorption data, the ladder selects the canonical normalized `CH^2` model.

Lean evidence:

- `SelectionFromLadderData`
- `CanonicalCH2NormalizationData`
- `canonicalCH2NormalizationData`
- `selection_from_ladder`
- `selection_from_closed_form_euclidean_ball`
- `selection_from_global_boundary_scalar_rigidity`

## Boundary Scalar-Obstruction Rigidity Companion

### Definition 2 and Lemma 4

Current PDF issue:

- "Purely scalar boundary obstruction" and "standard contact volume" are stated
  as prose-level conditions.

Lean-aligned revision:

- Add the formal ingredients explicitly:
  `StandardContactVolumeData`, `BoundaryContactVolumeNormalization`,
  `BoundaryContactResidue`, and `PurelyScalarBoundaryObstruction`.

Lean evidence:

- `StandardContactVolumeData`
- `BoundaryContactVolumeNormalization`
- `BoundaryContactResidue`
- `PurelyScalarBoundaryObstruction`
- `BoundaryLayerContactResidueData`

### Lemma 3 and Theorem 5

Current PDF issue:

- The off-diagonal deformation argument is expressed as a generic non-radiality
  statement.

Lean-aligned revision:

- State the formal witness route: mixed-coefficient, two-axis, and fiberwise
  nonconstant witnesses supply non-radial boundary data, which contradicts the
  purely scalar contact-residue package.

Lean evidence:

- `BoundaryFactorizationFormula`
- `BoundaryFactorizationData`
- `BoundaryRigidityProofData`
- `boundary_rigidity_proof_data`
- `BoundaryRigidityProofData.rejectsNonRadialBoundaryDeformation`
- `boundary_scalar_obstruction_rigidity`

### Corollary 6

Current PDF issue:

- The corollary says the Bergman class is selected, but does not identify the
  package carried forward into FPL.

Lean-aligned revision:

- State it as selection of a packaged Bergman power-law boundary model.

Lean evidence:

- `BoundaryPowerLawKernelData`
- `BoundaryBergmanPowerLawModel`
- `BoundaryRigidityProofData.toBoundaryBergmanPowerLawClass`
- `boundary_selection_of_bergman_model`
- `boundary_selection_of_bergman_class`

## Scalar-Obstruction Rigidity Companion

### Lemma 3: Boundary-Layer Scalar Asymptotic

Current PDF issue:

- The paper uses informal boundary-dominated/asymptotic language.

Lean-aligned revision:

- Replace this with the formal boundary-layer cutoff and sphere/contact moment
  route. Mention that the earlier irrelevant DCT-style phrasing is not part of
  the formal proof.

Lean evidence:

- `ComplexSphereContactMomentData`
- `BoundaryLayerCutoffMomentData`
- `BoundaryLayerScalarAsymptoticData`
- `singularPowerCutoff`
- `singularPowerCutoff.toBoundaryLayerScalarAsymptoticData`
- `MeasureTheory.Measure.toSphere`

### Propositions 4 and 5

Current PDF issue:

- The mixed-coefficient and nonconstant deformation witnesses are described
  analytically, but not as reusable witness constructors.

Lean-aligned revision:

- State the witness constructors explicitly: mixed coefficients give a
  non-scalar first variation, and fiberwise/two-axis nonconstancy gives the
  non-radial boundary obstruction.

Lean evidence:

- mixed-coefficient witness constructors in
  `Drk/Papers/ScalarObstructionRigidity/Basic.lean`
- spherical-average and boundary-layer witness data in
  `Drk/Papers/ScalarObstructionRigidity/SphericalAverage.lean`

### Theorem 6 and Corollary 7

Current PDF issue:

- The conclusion is local rigidity of the Bergman hyperbolic family, but the
  formalization splits the result across proof-data packages.

Lean-aligned revision:

- State the theorem as a data-carrying rigidity route that FPL imports, rather
  than as a single monolithic informal analytic proof.

Lean evidence:

- `ScalarObstructionRigidity` exported through `Drk/Papers/ScalarObstructionRigidity.lean`
- FPL imports it through `ScalarObstructionIntegralData` and the singular cutoff
  constructor.

## Global Bergman Rigidity Companion

### Abstract and Remark 7

Current PDF issue:

- The paper calls itself "programmatic" and says it does not claim a completed
  full global classification theorem.

Lean-aligned revision:

- Keep the caution, but sharpen it: the paper supplies a formal theorem
  interface and structured proof packages for the global route. The remaining
  analytic obligations are exactly the hypotheses stored in those packages.

Lean evidence:

- `RadialWeightPowerLawIdentity`
- `RadialWeightRigidityProofData`
- `TaylorPathBoundaryTransferData`
- `TaylorPathRigidityProofData`

### Theorem 1 and Taylor-Path Lemmas

Current PDF issue:

- The text describes the radial-weight and Taylor-path recurrence in ordinary
  analytic prose.

Lean-aligned revision:

- State the recurrence through finite coefficient convolution and boundary
  transfer data. The conclusion is a proof-data route to Bergman power-law form,
  not an implicit free-standing global classification.

Lean evidence:

- `RadialWeightPowerLawIdentity`
- `TaylorPathBoundaryTransferData`
- `TaylorPathRigidityProofData`
- `TaylorPathRigidityProofData.orderJCoefficientCorrection_eq_boundaryTransfer`
- `TaylorPathRigidityProofData.orderJCoefficientCorrection_deformationFactor`

### Global Topology Addendum

Current PDF issue:

- The companion PDF focuses on analytic Bergman rigidity and does not spell out
  the exact topology/domain package now consumed by FPL.

Lean-aligned revision:

- Add a short theorem or remark naming the package:
  completeness, simple connectedness, and normalized-ball identification are
  carried as `GlobalCH2TopologyData`.

Lean evidence:

- `CompleteGlobalModel`
- `SimplyConnectedGlobalModel`
- `NormalizedBallModel`
- `GlobalCH2TopologyData`
- `globalCH2TopologyData`

## Source Availability

- `papers/no-free-parameters/tex/no-free-parameters.tex` is the unified
  manuscript source and already contains the corrected pair-valued
  exact-closure note.
- The companion papers currently exist in the repo only as PDFs. To apply these
  edits directly, we should add or regenerate TeX sources for:
  `Boundary_Scalar_Obstruction_Rigidity`, `Rigidity_of_Berman`, and
  `Global_Bergman_Rigidity`.

## Suggested Edit Order

1. Update the FPL primitive-law language everywhere first. This is the most
   important conceptual correction.
2. Rewrite FPL Sections 2.3, 4, 5, 8.4-9.1, 12, and 13 against the Lean package
   names above.
3. Add a short "Formalization interface" paragraph to each companion paper so
   the FPL text can cite packages rather than re-prove companion-owned inputs.
4. Bring the companion TeX sources into the repo, then apply the companion
   edits directly.
5. Once the prose is updated, regenerate the claim tables from the revised
   statements and re-run the Lean claim-target audit.
