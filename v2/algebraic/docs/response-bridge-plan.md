# Application Response Bridge Plan

This note records a downstream application readout: how the intrinsic
Hermitian pair/triple/contact calculus may be interpreted by FPL
phase/contrast and generalized-forces interfaces.  The CH2 core supplies the
invariant identities; the response structures below are application targets,
not definitions of the CH2 calculus.

Checked Lean bridge:

```text
formalization/Stage4FPLBoundaryBridge.lean
```

The name is boundary-focused, but the file also checks the response-side bridge
objects:

```text
HermitianPhaseContrastBridge
HermitianResponseBridge
```

## Downstream FPL Phase/Contrast Target

FPL stores normalized overlap data in:

```text
/Users/socrates/projects/physics/fpl/Drk/Papers/NoFreeParameters/Overlap.lean
```

Relevant structures:

```text
HolomorphicNormalizedOverlapData
PhaseContrastOverlapData
KernelNormalizedOverlapData
ExactNormalizedCoincidenceData
```

The key FPL decomposition is:

```text
normalizedOverlap z w
  = phase z w * contrastProfile (contrast z w)
```

The downstream bridge reads the CH2 invariants:

```text
eta_H([z],[w]) = |h(z,w)|^2/(h(z,z)h(w,w))
q_H([z],[w])   = 1 - eta_H([z],[w])
T_H(z1,z2,z3)  = -h(z1,z2)h(z2,z3)h(z3,z1)
```

as the following application interpretation:

```text
eta_H or q_H
  -> contrast/modulus source

normalized h(z,w) phase and triple-product phase
  -> phase source

three-point Gram identity
  -> first polynomial compatibility condition between contrast and phase
```

The checked bridge structure is:

```text
HermitianPhaseContrastBridge P
```

with fields:

```text
overlap : PhaseContrastOverlapData P
hermitianPairModulusFeedsContrast : Prop
hermitianTriplePhaseFeedsPhase : Prop
normalizedOverlap_eq_hermitianReadout : Prop
```

This is intentionally a data target.  The analytic branch-specific theorem
will later fill in the propositions from the concrete selected `CH2` kernel.

The stronger checked selected-branch data target is:

```text
SelectedBranchHermitianPhaseContrastData P
```

It stores:

```text
overlap : PhaseContrastOverlapData P
hermitianPairModulus : P.Point -> P.Point -> R
hermitianPairPhase : P.Point -> P.Point -> Complex
hermitianTriplePhaseWitness : Type
hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex
contrast_eq_pairModulus
phase_eq_pairPhase
normalizedOverlap_eq_hermitianReadout
triplePhaseFeedsPhase
```

Checked consequences:

```text
SelectedBranchHermitianPhaseContrastData.toHermitianPhaseContrastBridge
SelectedBranchHermitianPhaseContrastData.phase_contrast_eq_from_hermitianReadout
SelectedBranchHermitianPhaseContrastData.contrast_eq_pairModulus_readout
SelectedBranchHermitianPhaseContrastData.phase_eq_pairPhase_readout
SelectedBranchHermitianPhaseContrastData.toEulerCancellationData
SelectedBranchHermitianPhaseContrastData.eulerDefect_eq_zero
```

Thus a selected Hermitian readout can feed not only the local bridge object,
but also the FPL Euler-cancellation theorem.  This remains an application
realization task; the CH2 kernel identities themselves are stated independently.

The checked selected-kernel split target is:

```text
HermitianBallKernelSplitInput P
SelectedBallLeftNormalizedFormulaInput P
```

It records:

```text
closedForm : ClosedFormEuclideanBergmanPowerLawData P
hermitianPairBase z w = 1 - <z,w>
hermitianDiagonalBase z = hermitianPairBase z z
normalizedPowerLaw_eq_phase_contrast
```

Checked consequences:

```text
selectedBallHermitianPairBase
selectedBallHermitianDiagonalBase
selectedBallLeftNormalizedPowerRatio
selectedBall_kernelOverlap_eq_leftNormalizedPowerRatio
SelectedBallLeftNormalizedFormulaInput.toLeftNormalizedHermitianBallKernelSplitInput
SelectedBallLeftNormalizedFormulaInput.toSelectedBranchHermitianPhaseContrastData
HermitianBallKernelSplitInput.modelKernel_eq_pairBase_power
HermitianBallKernelSplitInput.kernelOverlap_eq_pairBase_powerRatio
HermitianBallKernelSplitInput.kernelOverlap_eq_phase_contrast
HermitianBallKernelSplitInput.toClosedFormSelectedBranchPhaseContrastInput
HermitianBallKernelSplitInput.toSelectedBranchHermitianPhaseContrastData
HermitianBallKernelSplitInput.selected_normalizedOverlap_eq_phase_contrast
```

Thus the selected-kernel gap is now localized: supply the concrete
pair-modulus, left-radial, pair-phase, triple-phase, selected-contrast, and
contrast-profile formulas that make the canonical selected-ball
left-normalized power ratio equal phase times contrast.

## Generalized-Forces Target

The generalized-forces Lean intake lives in:

```text
/Users/socrates/projects/physics/fpl/Drk/Papers/GeneralizedForces.lean
```

Relevant structures:

```text
ResponseDirection
ExactClosureResponseHierarchy
PhaseRadialResponseBlocks
GeneralizedForcesIntake
SectorPullThroughTarget
ForcesStretchingInput
ForcesLocalStretchingIdentityTarget
ForcesLocalPointwiseFormulaShape
ForcesLocalPointwiseIdentitySourceTheorem
ForcesLocalPointwiseFourTermEqualityAudit
ForcesLocalPointwiseIdentitySourceProofQueue
```

One downstream application readout uses the response directions:

```text
q, u, A, Theta.
```

For such an application, the CH2 readouts may be interpreted as follows.  These
assignments are not part of the CH2 core calculus:

```text
Hermitian pair modulus / quadrance:
  eta_H, q_H, Delta_H
  -> radial/contrast response, Theta channel, H_ThetaTheta/H_qq targets

Hermitian triple-product phase:
  T_H and conjugate(T_H)
  -> phase/connection response, A channel, H_ATheta targets

Boundary contact spread:
  null incidence, boundary cross ratio, triple phase, contact residue
  -> boundary/contact load and residue response, T_uATheta targets
```

The checked bridge structure is:

```text
HermitianResponseBridge
```

with fields:

```text
hierarchy : ExactClosureResponseHierarchy
blocks : PhaseRadialResponseBlocks hierarchy
sectorPullThrough : SectorPullThroughTarget hierarchy
pairModulusFeedsRadialContrast : Prop
triplePhaseFeedsAResponse : Prop
boundaryContactFeedsResidueResponse : Prop
hAThetaAvailable : blocks.hAThetaAvailable
tUAThetaAvailable : blocks.tUAThetaAvailable
```

Checked accessors:

```text
HermitianResponseBridge.has_hATheta
HermitianResponseBridge.has_tUATheta
```

Stage 4 now also records the stronger local pointwise source hook:

```text
HermitianForcesLocalPointwiseSourceInput
```

This application wrapper starts from `SelectedHermitianResponseTheoremData`, adds the
remaining generalized-forces block gates `H_qq`, `H_uTheta`, and
`T_AThetaTheta`, and reuses the FPL constructors for:

```text
ForcesStretchingInput
ForcesLocalStretchingIdentityTarget
ForcesLocalPointwiseFormulaShape
ForcesLocalPointwiseIdentitySourceTheorem
ForcesLocalPointwiseFourTermEqualityAudit
ForcesLocalPointwiseIdentitySourceProofQueue
```

Checked readouts include the exact response-block reuse, the five-block
formula-shape gate, the pointwise source equality gate, the mixed-residual
slot, the projected `H_qq` damping-sign slot, the pre-integration flux slot,
the residual-minus-penalty-plus-flux sign convention, the exclusions of
first-response/thermodynamic-Hessian replacements, and the proof-queue claim
that the pointwise equality comes after all local source gates.  This remains
a generalized-forces source target, not a fluid continuation or regularity
theorem.

The endpoint-level application wrapper
`SelectedCH2ClosureCalculusLocalPointwiseForcesInput` anchors the same local
pointwise source to the response theorem data produced by a filled
`SelectedCH2ClosureCalculusTheoremData`.  The flattened Stage 5 source theorem
input can attach this package through
`SelectedCH2ClosureCalculusSourceTheoremInput.toSelectedCH2ClosureCalculusLocalPointwiseForcesInput`.
The endpoint wrapper now re-exposes the full local source theorem audit:
same phase/radial blocks, exact mixed residual, projected `H_qq`
damping-sign slot, pre-integration flux slot, residual-minus-penalty-plus-flux
sign convention, the two replacement exclusions, the no-periodic-cancellation
gate, the no-continuation gate, and the ordered proof queue.

The checked theorem-facing response data target is:

```text
SelectedHermitianResponseTheoremData P
```

It combines:

```text
phaseContrast : SelectedBranchHermitianPhaseContrastData P
boundaryChart : BoundaryChartToFPL P
response : HermitianResponseBridge
```

with proofs that:

```text
pairModulusFeedsRadialContrast
triplePhaseFeedsAResponse
boundaryContactFeedsResidueResponse
connectionDirectionSplits
firstResponsePullsThrough
hAThetaPullsThrough
tUAThetaPullsThrough
```

Checked consequences expose `H_ATheta`, `T_uATheta`, the phase/contrast
bridge, and the boundary-contact bridge from the same theorem-facing package.

The checked generalized-forces source constructor is:

```text
GeneralizedForcesCH2ResponseFormulaInput P
SelectedCH2BranchResponseFormulaInput P
SelectedCH2SingleBranchResponseFormulaInput P
GeneralizedForcesHermitianResponseInput P
```

The formula-level application target fixes the standard response-direction
assignment:

```text
configuration     -> q
transport/contact -> u
phase/connection  -> A
radial/contrast   -> Theta
```

Checked names:

```text
standardHermitianCH2ResponseDirectionAssignment
hermitianPairModulusFeedsRadialContrastStatement
hermitianTriplePhaseFeedsAResponseStatement
heisenbergBoundaryContactFeedsResidueResponseStatement
GeneralizedForcesCH2ResponseFormulaInput.ofCanonicalResponseChannels
GeneralizedForcesCH2ResponseFormulaInput.toGeneralizedForcesHermitianResponseInput
GeneralizedForcesCH2ResponseFormulaInput.toSelectedHermitianResponseTheoremData
SelectedCH2BranchResponseFormulaInput.ofCanonicalResponseChannels
SelectedCH2BranchResponseFormulaInput.toGeneralizedForcesCH2ResponseFormulaInput
SelectedCH2BranchResponseFormulaInput.response_phaseContrast_eq_kernel
SelectedCH2BranchResponseFormulaInput.response_boundaryChart_eq_boundary
SelectedCH2SingleBranchResponseFormulaInput.boundaryProvenance_eq_kernelProvenance
SelectedCH2SingleBranchResponseFormulaInput.toSelectedCH2ClosureCalculusTheoremData
```

The checked final assembly target is:

```text
SelectedCH2ClosureCalculusSourceInput P
```

The final selected application source theorem enters through the modular
certificates:

```text
SelectedCH2BoundarySourceCertificate P
SelectedCH2KernelSourceCertificate P
SelectedCH2ForcesSourceCertificate P
SelectedCH2ModularSourceCertificate P
SelectedCH2ModularSourceCertificateForSelection P selection
SelectedCH2ClosureCalculusSourceTheoremForSelection selection
```

The branch response source is conversion machinery:
`SelectedCH2BranchResponseFormulaInput` consumes the selected-boundary formula
source and selected-kernel branch formula source directly, fixes the response
phase/contrast data and boundary chart from them, and produces the lower-level
generalized-forces response formula source.  The branch closure source then
forgets to the lower-level target after requiring the boundary and kernel
source packages to use the same selected FPL branch provenance.  The Stage 5
`ofCanonicalBoundaryKernelPowerLaw` constructor is now the raw-field conversion
inside the modular certificate when the proof starts from boundary chart fields
and the selected closed-form boundary power-law package equality instead of
preassembled source packages.

It combines:

```text
HeisenbergContactAngularSourceInput P
LeftNormalizedHermitianBallKernelSplitInput P
GeneralizedForcesHermitianResponseInput P
```

with compatibility proofs that the response source uses the selected-kernel
phase/contrast data and the Heisenberg/contact boundary chart.  In the branch
response route, those two proofs are definitional; the single-branch wrapper
derives selected-branch agreement from two anchoring equalities against the named
FPL provenance.  Its checked
consequences expose selected response theorem data, boundary-contact bridge
data, Euler-cancellation data, and the `H_ATheta`/`T_uATheta` availability
gates.

It takes:

```text
phaseContrast : SelectedBranchHermitianPhaseContrastData P
boundaryChart : BoundaryChartToFPL P
intake : GeneralizedForcesIntake
sectorPullThrough : SectorPullThroughTarget intake.hierarchy
```

together with proofs of the intake availability gates, `H_ATheta` and
`T_uATheta` block availability, the canonical Hermitian response-channel
labels, and the sector pull-through claims.  Its checked constructor

```text
GeneralizedForcesHermitianResponseInput.toSelectedHermitianResponseTheoremData
```

fills `SelectedHermitianResponseTheoremData`.  The remaining response-side
task is therefore to supply the generalized-forces source proofs, not to invent
another bridge interface.

## Sector Pull-Through Reading

An optional DRK interpretation can read these invariants through the sector
split:

```text
A = A_3 + A_2 + A_1
```

and the corresponding response targets:

```text
R_A       = R_A3 + R_A2 + R_A1
H_ATheta  = H_A3Theta + H_A2Theta + H_A1Theta
T_uATheta = T_uA3Theta + T_uA2Theta + T_uA1Theta
```

Recommended assignment:

```text
A_3:
  rank-three carrier phase response from the ambient Hermitian line data

A_2:
  local-frame/Hopf-chain phase response from positive-pole chains and S^3
  contact boundary data

A_1:
  shared scalar phase normalization fixed by exact representative closure
```

This assignment must remain downstream of the mathematical calculus.  The
calculus proves the invariant and descent identities; the response paper owns
the sectoral dynamics.

## Application Theorem Targets

The next proof targets are:

```text
HermitianPair.toPhaseContrastOverlap
HermitianTripleProduct.toPhaseContrastPhase
HermitianBoundaryContactSpread.toResponseBridge
HermitianResponseBridge.sectorPullThrough_consumes_triplePhase
HermitianResponseBridge.sectorPullThrough_consumes_boundaryContact
```

All of these should initially be data constructors with explicit hypotheses,
not automatic consequences.  This keeps the exact-closure provenance visible.
