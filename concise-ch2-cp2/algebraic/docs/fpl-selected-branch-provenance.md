# FPL Selected-Branch Provenance

This note records the checked bridge from the FPL theorem ladder into the
algebraic `CH2` closure calculus.

The checked Lean target is:

```text
FPLSelectedCH2BranchProvenance
```

It is built from:

```text
NoFreeParameters.SelectionFromLadderData
```

and exposes the selected FPL branch data needed by the boundary, kernel, and
response source packages.

## 1. What It Provides

The provenance object stores:

```text
selection
canonical
hyperbolicData
boundaryModel
globalPowerLaw
```

with definitional equalities back to the FPL ladder output.

Checked constructor:

```text
FPLSelectedCH2BranchProvenance.ofSelection
```

Checked consequences:

```text
FPLSelectedCH2BranchProvenance.canonical_realDimension_eq_four
FPLSelectedCH2BranchProvenance.canonical_complexDimension_eq_two
FPLSelectedCH2BranchProvenance.standardContactResidue
FPLSelectedCH2BranchProvenance.standardContactResidue_hasStandardContactVolume
FPLSelectedCH2BranchProvenance.standardContactResidue_totalVolume_ne_zero
FPLSelectedCH2BranchProvenance.standardContactResidue_coefficient_ne_zero
FPLSelectedCH2BranchProvenance.toBoundaryContactSpreadFPLBridge
FPLSelectedCH2BranchProvenance.boundaryContactSpreadBridge_contactResidue_eq
FPLSelectedCH2BranchProvenance.boundaryContactSpreadBridge_standardContactVolume_eq
FPLSelectedCH2BranchProvenance.boundaryContactSpreadBridge_totalVolume_ne_zero
FPLSelectedCH2BranchProvenance.boundaryContactSpreadBridge_coefficient_ne_zero
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_exponent_ne_zero
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_kernel_eq
FPLSelectedCH2BranchProvenance.globalPowerLaw_kernel_eq
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel
FPLSelectedCH2BranchProvenance.globalPowerLaw_kernel_hermitian
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_hermitian
```

## 2. Why It Matters

The remaining source packages should all be anchored in the same FPL-selected
branch:

```text
HeisenbergContactAngularSourceInput
SelectedHeisenbergContactAngularFormulaInput
SelectedBallLeftNormalizedFormulaInput
SelectedBallLeftNormalizedBranchFormulaInput
GeneralizedForcesCH2ResponseFormulaInput
SelectedCH2BranchResponseFormulaInput
SelectedCH2SingleBranchResponseFormulaInput
SelectedCH2ClosureCalculusSourceTheoremInput
SelectedCH2BoundarySourceCertificate
SelectedCH2KernelSourceCertificate
SelectedCH2ForcesSourceCertificate
SelectedCH2ModularSourceCertificate
SelectedCH2ModularSourceCertificateForSelection
SelectedCH2ClosureCalculusSourceTheoremForSelection
SelectedCH2ClosureCalculusFormulaSourceInput
SelectedCH2ClosureCalculusProvenancedFormulaSourceInput
```

The provenance bridge prevents these from silently using unrelated choices of
boundary residue, kernel branch, or response hierarchy.

For the boundary source, it supplies the selected standard contact residue,
its nonzero standard contact-volume data, and, in the same universe used by
the algebraic calculus, a checked `BoundaryContactSpreadFPLBridge` built
directly from that selected residue.  `SelectedHeisenbergContactAngularFormulaInput`
uses these provenance fields by construction.  It does not prove the
Heisenberg chart, angular-factor compatibility, or `theta wedge dtheta`
density identification.

For the kernel source, it supplies the selected boundary Bergman power-law
exponent, equality with the reproduction kernel, agreement with the selected
global Bergman power-law model, Hermitian kernel symmetry, and canonical
complex dimension two.  The selected-kernel source still has to prove that its
closed-form Euclidean ball has the selected boundary power-law kernel package
and has dimension two.  Lean now derives the boundary power-law model-kernel
and exponent equalities from that power-law package equality via
`SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanBoundaryPowerLaw`.
The stronger full-boundary-model constructor
`SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanBoundaryModel`
remains available when contact/deformation fields have also been identified.
The provenance bridge itself does not choose the closed-form Euclidean-ball
data.

For the response source, it anchors the selected branch and canonical real
dimension.  It does not prove the generalized-forces intake availability or
sector pull-through theorem.

## 3. Preferred Use

The preferred final source theorem should take one selected-ladder object:

```text
selection : SelectionFromLadderData P
```

and then derive one `FPLSelectedCH2BranchProvenance P` through the checked
provenance constructor.  The preferred checked wrappers are now:

```text
SelectedCH2BoundarySourceCertificate
SelectedCH2KernelSourceCertificate
SelectedCH2ForcesSourceCertificate
SelectedCH2ModularSourceCertificate
SelectedCH2ModularSourceCertificateForSelection
SelectedCH2ClosureCalculusSourceTheoremForSelection
SelectedCH2ClosureCalculusSourceTheoremInput
SelectedCH2ClosureCalculusBranchFormulaSourceInput
```

The modular source certificate consumes the selected-boundary formula source,
selected-kernel branch formula source, and generalized-forces response source
fields through separate boundary, kernel, and forces certificates.  Its
conversion to the branch/flattened response route fixes, by construction, that
the response source uses:

```text
branch-derived phase/contrast data
branch-derived Heisenberg/contact chart
```

The branch closure wrapper then requires that boundary and kernel use the same
selected branch.

The single-branch wrapper makes that last requirement explicit by storing the
one provenance object and checking both embedded formula sources against it.
The flattened source theorem input is the theorem-facing version of the same
idea: the source theorem supplies the provenance, both formula sources, and the
generalized-forces response fields directly.

This keeps the project honest: the calculus is not assembled from abstractly
compatible inputs only, but from the same FPL-selected `CH2` branch.
