# Generalized Forces Source Obstruction

Audit date: 2026-05-26.

This note records why the generalized-forces response source is still a real
source theorem and not a definitional construction from the existing FPL
records.

## Checked FPL Records

The generalized-forces Lean intake defines the response vocabulary:

```text
ResponseDirection.q
ResponseDirection.u
ResponseDirection.A
ResponseDirection.Theta
```

and the abstract exact-closure hierarchy:

```text
ExactClosureResponseHierarchy
```

with first, Hessian, and third-response slots.  It also defines:

```text
PhaseRadialResponseBlocks
GeneralizedForcesIntake
SectorPullThroughTarget
ForcesStretchingInput
ForcesLocalStretchingIdentityTarget
ForcesLocalPointwiseIdentitySourceTheorem
ForcesLocalPointwiseIdentitySourceProofQueue
```

The CH2 calculus already fixes the standard sector assignment:

```text
configuration     -> q
transport/contact -> u
phase/connection  -> A
radial/contrast   -> Theta
```

and Stage 4/5 check that filled generalized-forces input feeds:

```text
GeneralizedForcesCH2ResponseFormulaInput
SelectedCH2BranchResponseFormulaInput
SelectedCH2SingleBranchResponseFormulaInput
SelectedHermitianResponseTheoremData
SelectedCH2ClosureCalculusTheoremData
```

The branch wrappers also check that the response source uses the selected
kernel phase/contrast data and the selected boundary chart by construction.

## What Is Not Definitional

The generalized-forces intake module is deliberately conservative.  It records
the theorem targets needed by downstream papers, but it does not assert the
availability of those targets as theorems.

In particular, the following fields are propositions stored in an intake
object, not automatically proved facts:

```text
intake.sectorVocabularyAvailable
intake.responseCalculusAvailable
intake.noFluidRegularityTheoremClaimed
intake.phaseRadialBlocks.hAThetaAvailable
intake.phaseRadialBlocks.tUAThetaAvailable
sectorPullThrough.connectionDirectionSplits
sectorPullThrough.firstResponsePullsThrough
sectorPullThrough.hAThetaPullsThrough
sectorPullThrough.tUAThetaPullsThrough
```

Therefore Lean cannot construct:

```text
SelectedCH2ForcesSourceCertificate
```

merely by importing `Drk.Papers.GeneralizedForces`.

There is an important vacuity guard here.  The current generalized-forces
records are theorem-target interfaces: their gate fields are arbitrary
`Prop`s.  A synthetic intake whose labels are all chosen to be `True` would
typecheck, but it would not be a DRK/FPL source theorem.  The selected CH2
calculus therefore treats the forces block as discharged only when the gates
are supplied by a named generalized-forces source package or by proofs tied to
the intended exact-closure response hierarchy.  Passing a fabricated `True`
intake is a formal inhabitant of the abstract interface, not completion of the
paper obligation.

The source proof must choose an intake hierarchy and prove that the sector
vocabulary, response calculus, block availability, and pull-through gates hold
for the selected CH2 response interpretation.  The certificate also keeps the
explicit guard that this is not a fluid regularity theorem.

Stage 5 now checks the converse projection: any already filled response-source
package supplies both the raw forces source theorem and the minimal forces
certificate by forgetting the boundary/kernel labels and retaining the
generalized-forces gates.  The checked raw-data/source-theorem constructors
are:

```text
SelectedCH2RawForcesSourceData.ofHermitianResponseInput
SelectedCH2RawForcesSourceData.ofCH2ResponseFormulaInput
SelectedCH2RawForcesSourceData.ofBranchResponseFormulaInput
SelectedCH2RawForcesSourceData.ofSingleBranchResponseFormulaInput
SelectedCH2RawForcesSourceData.ofSourceTheoremInput
selectedCH2ForcesSourceTheorem_of_HermitianResponseInput
selectedCH2ForcesSourceTheorem_of_CH2ResponseFormulaInput
selectedCH2ForcesSourceTheorem_of_BranchResponseFormulaInput
selectedCH2ForcesSourceTheorem_of_SingleBranchResponseFormulaInput
selectedCH2ForcesSourceTheorem_of_SourceTheoremInput
```

The checked certificate constructors are:

```text
SelectedCH2ForcesSourceCertificate.ofHermitianResponseInput
SelectedCH2ForcesSourceCertificate.ofCH2ResponseFormulaInput
SelectedCH2ForcesSourceCertificate.ofBranchResponseFormulaInput
SelectedCH2ForcesSourceCertificate.ofSingleBranchResponseFormulaInput
SelectedCH2ForcesSourceCertificate.ofSourceTheoremInput
```

Thus the remaining obligation may be discharged either by filling the raw
certificate fields directly or by producing one of the richer response-source
packages already used in the theorem ladder.

## Exact Remaining Forces Data

The missing theorem must provide the fields of:

```text
SelectedCH2ForcesSourceCertificate
```

namely:

```text
intake : GeneralizedForcesIntake
sectorPullThrough : SectorPullThroughTarget intake.hierarchy
sectorVocabularyAvailable_proof
responseCalculusAvailable_proof
noFluidRegularityTheoremClaimed_proof
hAThetaAvailable_proof
tUAThetaAvailable_proof
connectionDirectionSplits_proof
firstResponsePullsThrough_proof
hAThetaPullsThrough_proof
tUAThetaPullsThrough_proof
```

The stronger local pointwise route additionally requires:

```text
hqqAvailable
hUThetaAvailable
tAThetaThetaAvailable
local stretching source-shape gates
exact residual gate
damping-sign gate
pre-integration flux gate
replacement-exclusion gates
no-periodic-cancellation gate
pointwise equality after all local gates
```

Those stronger fields feed `HermitianForcesLocalPointwiseSourceInput`, not the
minimal selected CH2 closure-calculus source theorem.

## Consequence

The response source completion is not blocked by missing CH2 invariant
plumbing.  Pair modulus, triple phase, and boundary contact already feed the
canonical response-channel labels.  It is blocked by the generalized-forces
paper proving the exact response hierarchy availability and sector
pull-through theorems required by `SelectedCH2ForcesSourceCertificate`, while
remaining upstream of any downstream Navier-Stokes regularity or continuation
claim.  Once those gates are proved in any filled response-source package, the
minimal modular forces certificate is now an automatic checked projection.
