# Selected Kernel Source Obstruction

Audit date: 2026-05-26.

This note records why the selected Euclidean-ball kernel source is still a real
source theorem and not a definitional construction from the existing FPL
records.

## Checked FPL Records

The FPL boundary scalar-obstruction layer already defines closed-form
Euclidean-ball power-law data:

```text
ClosedFormEuclideanBergmanPowerLawData P
```

with fields:

```text
dimension
exponent
exponent_ne_zero
identify : P.Point ~= ComplexEuclideanOpenUnitBall dimension
kernel_eq_closedForm
```

and a checked package conversion:

```text
ClosedFormEuclideanBergmanPowerLawData.toBoundaryPowerLawKernelData
```

The selected FPL branch provenance exposes:

```text
FPLSelectedCH2BranchProvenance.boundaryModel.powerLaw
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_exponent_ne_zero
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_kernel_eq
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel
FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_hermitian
FPLSelectedCH2BranchProvenance.canonical_complexDimension_eq_two
```

Stage 4 also checks the useful reduction:

```text
SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanBoundaryPowerLaw
```

which builds the selected-kernel formula source from:

```text
closedForm : ClosedFormEuclideanBergmanPowerLawData P
closedForm.toBoundaryPowerLawKernelData =
  provenance.boundaryModel.powerLaw
closedForm.dimension = 2
```

From the package equality, Lean derives the fieldwise selected-kernel readouts:

```text
closedForm_modelKernel_matches_boundaryPowerLaw
closedForm_exponent_matches_boundaryPowerLaw
closedForm_toBoundaryPowerLawKernelData_eq_boundaryPowerLaw
closedForm_modelKernel_matches_globalPowerLaw
closedForm_dimension_eq_two
```

## What Is Not Definitional

The selected provenance contains a boundary power-law package, but it does not
choose a Euclidean-ball chart:

```text
P.Point ~= ComplexEuclideanOpenUnitBall 2
```

and it does not store a proof that its selected boundary power-law package is
the package produced by a specific closed-form Euclidean-ball kernel.

Therefore Lean cannot construct

```text
SelectedCH2KernelSourceCertificate
```

merely by unfolding `FPLSelectedCH2BranchProvenance.ofSelection`.

The selected branch tells us that the boundary-selected kernel agrees with the
reproduction kernel and with the global Bergman power-law kernel.  The missing
closed-form theorem must identify that selected power-law package with the
specific complex-ball formula

```text
(1 - <z,w>)^(-gamma)
```

under a chosen equivalence between `P.Point` and the unit ball.

## Exact Remaining Kernel Data

The missing theorem must provide the fields of:

```text
SelectedCH2KernelSourceCertificate P provenance
```

namely:

```text
closedForm :
  ClosedFormEuclideanBergmanPowerLawData P

closedForm_powerLaw_eq_selected :
  closedForm.toBoundaryPowerLawKernelData =
    provenance.boundaryModel.powerLaw

closedForm_dimension_eq_two :
  closedForm.dimension = 2
```

Stage 5 now also checks the fieldwise constructor:

```text
SelectedCH2KernelSourceCertificate.ofFieldwiseBoundaryPowerLaw
```

This reduces the package equality to:

```text
closedForm.modelKernel =
  provenance.boundaryModel.powerLaw.modelKernel

closedForm.exponent =
  provenance.boundaryModel.powerLaw.exponent

closedForm.dimension = 2
```

and then uses the checked boundary-power-law package extensionality theorem to
fill `closedForm_powerLaw_eq_selected`.

There is an even sharper checked constructor:

```text
SelectedCH2KernelSourceCertificate.selectedNormalizedBallEquiv
SelectedCH2KernelSourceCertificate.ofSelectedNormalizedBallKernelFormula
SelectedCH2KernelSourceCertificate.ofSelectedBoundaryPowerLawModelKernelFormula
SelectedCH2KernelSourceCertificate.ofSelectedGlobalPowerLawModelKernelFormula
```

It extracts the selected normalized-ball equivalence from FPL provenance and
reduces the kernel certificate to the explicit pulled-back formula:

```text
P.Kernel =
  pulledBackComplexEuclideanBallPowerLawKernel
    2
    provenance.boundaryModel.powerLaw.exponent
    (selectedNormalizedBallEquiv provenance)
```

The two model-kernel variants let the source proof target either:

```text
provenance.boundaryModel.powerLaw.modelKernel =
  pulledBackComplexEuclideanBallPowerLawKernel
    2 provenance.boundaryModel.powerLaw.exponent
    (selectedNormalizedBallEquiv provenance)
```

or:

```text
(FPLSelectedCH2BranchProvenance.globalPowerLaw provenance).powerLaw.modelKernel =
  pulledBackComplexEuclideanBallPowerLawKernel
    2 provenance.boundaryModel.powerLaw.exponent
    (selectedNormalizedBallEquiv provenance)
```

At the raw source-theorem layer, Stage 5 now also checks:

```text
SelectedCH2RawKernelSourceData.ofSelectedNormalizedBallKernelFormula
SelectedCH2RawKernelSourceData.ofSelectedBoundaryPowerLawModelKernelFormula
SelectedCH2RawKernelSourceData.ofSelectedGlobalPowerLawModelKernelFormula
selectedCH2KernelSourceTheoremAt_of_selectedNormalizedBallKernelFormula
selectedCH2KernelSourceTheoremAt_of_selectedBoundaryPowerLawModelKernelFormula
selectedCH2KernelSourceTheoremAt_of_selectedGlobalPowerLawModelKernelFormula
selectedCH2KernelSourceTheoremAt_iff_boundaryPowerLaw_modelKernel_eq_selectedBallFormula
selectedCH2KernelSourceTheoremAt_iff_kernel_eq_selectedBallFormula
selectedCH2KernelSourceTheoremForSelection_of_selectedNormalizedBallKernelFormula
selectedCH2KernelSourceTheoremForSelection_of_selectedBoundaryPowerLawModelKernelFormula
selectedCH2KernelSourceTheoremForSelection_of_selectedGlobalPowerLawModelKernelFormula
selectedCH2KernelSourceTheoremForSelection_iff_boundaryPowerLaw_modelKernel_eq_selectedBallFormula
selectedCH2KernelSourceTheoremForSelection_iff_kernel_eq_selectedBallFormula
```

Stage 5 then composes any of these entry points with the already checked
selected boundary/global power-law kernel equalities.  Thus the preferred
kernel proof can now target a concrete formula in the selected FPL normalized
ball chart at the whole-kernel, boundary model-kernel, or global model-kernel
layer.  The direct `of_*` theorem constructors let source proofs discharge the
fixed-provenance or selected-ladder kernel theorem without manually applying
the corresponding iff lemma.  The constructors then fill the closed-form
package, the fieldwise exponent/model-kernel matches, the boundary power-law
package equality, and dimension two.  This is also why a modular kernel
certificate is not converted back to raw kernel source data without an extra
selected-chart identification.

Equivalently, one may use the stronger full-boundary-model route:

```text
SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanBoundaryModel
```

but that requires identifying the closed-form package with the selected full
boundary model, including contact residue and deformation data.  The preferred
kernel-only route is the power-law package equality above; the contact residue
and density are owned by the boundary source certificate.

## Consequence

The kernel source completion is not blocked by missing algebraic
phase/contrast formulas.  Those are checked in the canonical selected-ball
readout layer.  It is blocked by the need to select the actual Euclidean-ball
closed-form package for the FPL branch and prove that its boundary power-law
kernel data is exactly the selected FPL boundary power-law package, with
complex dimension two.
