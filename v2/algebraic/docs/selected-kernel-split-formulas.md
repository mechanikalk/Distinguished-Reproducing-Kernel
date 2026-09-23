# Normalized-Ball Kernel Split Formulas

This note records the intrinsic normalized-ball kernel split for the `CH2`
calculus.  Downstream selected-branch source targets may compare their stored
kernel packages with this split, but the formulas below are defined before any
application layer is chosen.

The checked Lean targets are:

```text
CH2Core.NormalizedBallKernelCore.LeftNormalizedFactorizationCore
HermitianBallKernelSplitInput
LeftNormalizedHermitianBallKernelSplitInput
SelectedBallLeftNormalizedFormulaInput
NaturalSelectedBallLeftNormalizedSourceInput
ProvenancedSelectedBallLeftNormalizedSourceInput
SelectedBallLeftNormalizedBranchFormulaInput
LeftNormalizedContrastCoordinateData
```

The point of this note is to distinguish the natural left-normalized split
from the optional stronger decoder target.

The CH2-only core now checks the application-independent part of this split:
`NormalizedBallKernelCore.leftNormalizedBaseRatio`,
`NormalizedBallKernelCore.leftNormalizedPowerRatio_eq_baseRatio_power`,
`NormalizedBallKernelCore.cartanTripleProduct_reverse_eq_star`, and
`NormalizedBallKernelCore.LeftNormalizedFactorizationCore.leftNormalizedPowerRatio_eq_phase_contrast`.
It also instantiates the normalized-ball kernel core on two concrete `C^2`
open-ball charts.  The coordinate chart `ComplexTwoBallPoint` proves diagonal
nonvanishing from the open-ball inequality.  The Hilbert-space chart
`ComplexEuclideanTwoBallPoint` proves full pair-base nonvanishing by
Cauchy-Schwarz:

```text
complexEuclideanTwoBallPairBase_ne_zero
complexEuclideanTwoBallKernelCore_pairBase_ne_zero
```

The core now uses that nonvanishing theorem to build the natural unit-pair-base
factorization in the Hilbert-space two-ball chart:

```text
complexEuclideanTwoBallPairModulus
complexEuclideanTwoBallLeftRadialWeight
complexEuclideanTwoBallLeftNormalizedContrast
complexEuclideanTwoBallUnitPairBase
complexEuclideanTwoBallNaturalFactorizationCore
complexEuclideanTwoBall_leftNormalizedPowerRatio_eq_phase_contrast
```

The FPL-facing names below are downstream instantiations of that core pattern.

## 1. Ball Kernel Notation

On the Euclidean ball model, write

```text
B(z,w) = 1 - <z,w>
D(z)   = B(z,z) = 1 - ||z||^2.
```

For interior points, `D(z)` is positive real.  The selected power-law kernel is

```text
K_gamma(z,w) = B(z,w)^(-gamma).
```

The intrinsic left-normalized CH2 kernel ratio is:

```text
N_gamma(z,w)
  = K_gamma(z,w) / K_gamma(z,z)
  = B(z,w)^(-gamma) / D(z)^(-gamma)
  = (B(z,w) / D(z))^(-gamma).
```

Downstream FPL overlap constructors are required to match this normalization.
The corresponding formula is checked abstractly by:

```text
kernelOverlap_eq_closedFormBall
HermitianBallKernelSplitInput.kernelOverlap_eq_pairBase_powerRatio
selectedBall_kernelOverlap_eq_leftNormalizedPowerRatio
```

The canonical selected-ball formula vocabulary is now named in Lean as:

```text
selectedBallHermitianPairBase
selectedBallHermitianDiagonalBase
selectedBallHermitianPairBase_conj_symm
selectedBallHermitianPairBase_center_left
selectedBallHermitianPairBase_center_right
selectedBallHermitianDiagonalBase_center
selectedBallLeftNormalizedPowerRatio
selectedBallLeftNormalizedPowerRatio_self
selectedBallLeftNormalizedPowerRatio_center_left
SelectedBallLeftNormalizedFormulaInput.selected_normalizedOverlap_eq_leftNormalizedPowerRatio
SelectedBallLeftNormalizedFormulaInput.selected_normalizedOverlap_self
SelectedBallLeftNormalizedFormulaInput.selected_normalizedOverlap_center_left
SelectedBallLeftNormalizedBranchFormulaInput.pairModulus_is_abs_pairBase_readout
SelectedBallLeftNormalizedBranchFormulaInput.leftRadialWeight_is_diagonalBase_readout
SelectedBallLeftNormalizedBranchFormulaInput.selectedContrast_is_pairModulus_div_leftRadial_readout
SelectedBallLeftNormalizedBranchFormulaInput.pairPhase_is_unitPairBase_power_readout
SelectedBallLeftNormalizedBranchFormulaInput.contrastProfile_is_powerLaw_readout
SelectedBallLeftNormalizedBranchFormulaInput.triplePhase_is_cartanProduct_readout
SelectedBallLeftNormalizedBranchFormulaInput.naturalFactorizationUsesTheseReadouts_readout
selectedBall_modelKernel_eq_pairBase_power
selectedBall_modelKernel_diag_eq_diagonalBase_power
```

These checked normalizations say that the canonical pair base is Hermitian,
that the Euclidean closed-form center has pair and diagonal base equal to `1`,
that the left-normalized power ratio is `1` on the diagonal, and that it is
also `1` on the left at the center.  The selected FPL
`PhaseContrastOverlapData` normalized overlap is identified with that ratio,
so it inherits the same diagonal and center-left normalization.  Thus the
remaining source theorem is not allowed to choose an exotic normalization for
the selected-ball overlap.

## 2. Natural Phase/Contrast Split

Let

```text
R_L(z,w) = |B(z,w)| / D(z),
U(z,w)   = B(z,w) / |B(z,w)|
```

when `B(z,w) != 0`.  Then

```text
N_gamma(z,w)
  = U(z,w)^(-gamma) * R_L(z,w)^(-gamma).
```

So the natural left-normalized choices are:

```text
hermitianPairPhase(z,w) = U(z,w)^(-gamma)
selectedContrast(z,w)  = R_L(z,w)
contrastProfile(r)     = r^(-gamma)
```

This fills the intended equation:

```text
normalizedPowerLaw_eq_phase_contrast :
  B(z,w)^(-gamma) / D(z)^(-gamma)
    = hermitianPairPhase(z,w) * contrastProfile(selectedContrast(z,w)).
```

This is the clean analytic target for:

```text
LeftNormalizedHermitianBallKernelSplitInput
```

There is also a sharper canonical constructor target:

```text
SelectedBallLeftNormalizedFormulaInput
```

It fixes the pair base and diagonal base to the selected ball formulas above,
so the remaining kernel proof is exactly:

```text
selectedBallLeftNormalizedPowerRatio(z,w)
  =
  hermitianPairPhase(z,w) * contrastProfile(selectedContrast(z,w)).
```

The checked constructor

```text
SelectedBallLeftNormalizedFormulaInput.toLeftNormalizedHermitianBallKernelSplitInput
```

then fills the full `LeftNormalizedHermitianBallKernelSplitInput`.

To rule out degenerate formula witnesses, the natural source target is:

```text
NaturalSelectedBallLeftNormalizedSourceInput
```

It wraps `SelectedBallLeftNormalizedFormulaInput` and requires the intended
readout identifications:

```text
pairModulus_is_abs_pairBase
leftRadialWeight_is_diagonalBase
selectedContrast_is_pairModulus_div_leftRadial
pairPhase_is_unitPairBase_power
contrastProfile_is_powerLaw
triplePhase_is_cartanProduct
naturalFactorizationUsesTheseReadouts
```

The selected-ball base nonvanishing needed by the left normalization is now
checked as:

```text
selectedBallHermitianPairBase_ne_zero
selectedBallHermitianDiagonalBase_ne_zero
```

The preferred branch-level kernel source is:

```text
SelectedBallLeftNormalizedBranchFormulaInput
```

It takes the selected FPL branch provenance, the closed-form Euclidean-ball
kernel, the natural phase/contrast readouts, and the natural-readout
identification proofs.  It produces:

```text
SelectedBallLeftNormalizedFormulaInput
NaturalSelectedBallLeftNormalizedSourceInput
ProvenancedSelectedBallLeftNormalizedSourceInput
```

and fills pair-base and diagonal-base nonvanishing automatically from
`selectedBallHermitianPairBase_ne_zero` and
`selectedBallHermitianDiagonalBase_ne_zero`.

## 3. What The FPL Closed Form Already Supplies

Unlike the boundary/contact source, the selected-kernel source is not blocked
by an abstract carrier identification.  The FPL closed-form Euclidean ball data
already contains:

```text
ClosedFormEuclideanBergmanPowerLawData.dimension
ClosedFormEuclideanBergmanPowerLawData.exponent
ClosedFormEuclideanBergmanPowerLawData.identify
ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model
```

and the upstream/FPL power-law layer proves:

```text
complexEuclideanBallBergmanPowerLawKernel
complexEuclideanBallBergmanPowerLawKernel_hermitian
ClosedFormEuclideanBergmanPowerLawData.modelKernel_hermitian
ClosedFormEuclideanBergmanPowerLawData.modelKernel_center_left
ClosedFormEuclideanBergmanPowerLawData.modelKernel_center_right
ClosedFormEuclideanBergmanPowerLawData.kernel_diag_ne_zero
```

The algebraic bridge therefore fixes the canonical pair base

```text
B(z,w) = 1 - <identify z, identify w>
```

and diagonal base

```text
D(z) = B(z,z).
```

The remaining selected-kernel source theorem is not the existence of the
power-law kernel, and it is no longer the choice of the split.  The preferred
constructor fixes the intended split:

```text
|B(z,w)|,       D(z),       |B(z,w)| / D(z),
unit(B(z,w))^(-gamma),      r^(-gamma),
-B(z1,z2)B(z2,z3)B(z3,z1).
```

Those readouts are tied to the FPL `PhaseContrastOverlapData` by the named
factorization proof in `SelectedBallLeftNormalizedBranchFormulaInput`.  This is
why the remaining kernel source theorem is now exactly the selected-branch
identification: the actual FPL provenance object, the closed-form Euclidean
ball package, the equality
`closedForm.toBoundaryPowerLawKernelData = provenance.boundaryModel.powerLaw`,
and the dimension fact `closedForm.dimension = 2`.

The branch-level source now also records the CH2-specific dimension anchor:

```text
closedForm_dimension_eq_selectedComplexDimension :
  closedForm.dimension =
    provenance.canonical.globalIdentification.curvature.complexDimension
```

Since the selected provenance proves

```text
FPLSelectedCH2BranchProvenance.canonical_complexDimension_eq_two
```

the checked readouts include:

```text
SelectedBallLeftNormalizedBranchFormulaInput.closedForm_dimension_eq_two
SelectedCH2ClosureCalculusSourceTheoremInput.closedForm_dimension_eq_two
```

## 4. Relation To Symmetric Pair Modulus

The symmetric Hermitian pair modulus associated to the ball base is:

```text
M_sym(z,w) = |B(z,w)|^2 / (D(z) D(w)).
```

The left-normalized contrast is related by:

```text
R_L(z,w)^2
  = |B(z,w)|^2 / D(z)^2
  = M_sym(z,w) * D(w) / D(z).
```

Thus the left-normalized FPL contrast is not purely the symmetric pair
modulus.  It also remembers a left/right radial denominator ratio.

Equivalently, one may use the nonsymmetric base modulus

```text
M_base(z,w) = |B(z,w)|
L(z)        = D(z)
R_L(z,w)    = M_base(z,w) / L(z).
```

This is why the Lean target separates:

```text
hermitianPairModulus
leftRadialWeight
selectedContrast
```

and records that the selected contrast packages pair and left-radial data.

## 5. Decoder Target

The optional checked decoder target is:

```text
LeftNormalizedContrastCoordinateData
```

It requires maps:

```text
recoverPairModulus : R -> R
recoverLeftRadialWeight : R -> R
```

with:

```text
recoverPairModulus(selectedContrast(z,w))
  = hermitianPairModulus(z,w)

recoverLeftRadialWeight(selectedContrast(z,w))
  = leftRadialWeight(z).
```

This is stronger than the natural scalar contrast formula.  It is appropriate
only if `selectedContrast` is deliberately chosen as an encoded real coordinate
that carries both pieces of data.  If the analytic source uses the natural
contrast

```text
selectedContrast(z,w) = |B(z,w)| / D(z),
```

then the decoder target should be treated as optional, not automatic.

## 6. Triple-Phase Source

The pair phase above is a two-point phase.  The DRK phase/connection channel
also needs the triple-product source:

```text
T_H(z1,z2,z3)
  = -B(z1,z2) B(z2,z3) B(z3,z1)
```

or, depending on whether the ball chart uses `B = 1 - <z,w>` rather than the
ambient homogeneous Hermitian form, the corresponding homogeneous triple
product before dehomogenization.

The source theorem must state precisely how the triple phase feeds the
two-point phase readout used in `PhaseContrastOverlapData`.  In Lean this is
the field:

```text
triplePhaseFeedsPhase
```

inside `LeftNormalizedHermitianBallKernelSplitInput`.

## 7. Preferred Source Theorem Shape

The preferred selected-kernel source theorem should prove:

```text
exists kernel : SelectedBallLeftNormalizedBranchFormulaInput P,
  kernel.hermitianPairModulus = selectedBallPairModulus kernel.closedForm
  and kernel.leftRadialWeight =
        selectedBallLeftRadialWeight kernel.closedForm
  and kernel.selectedContrast =
        selectedBallLeftNormalizedContrast kernel.closedForm
  and kernel.hermitianPairPhase =
        selectedBallPairPhase kernel.closedForm
  and kernel.contrastProfile =
        selectedBallPowerContrastProfile kernel.closedForm
  and kernel.hermitianTriplePhase (z1,z2,z3) =
        selectedBallCartanTripleProduct kernel.closedForm z1 z2 z3
  and kernel.normalizedPowerRatio_eq_phase_contrast
        -- filled by selectedBallNaturalFactorization kernel.closedForm
  and kernel.closedForm_kernel_eq_model
  and kernel.closedForm_modelKernel_hermitian
  and kernel.closedForm_modelKernel_center_left
  and kernel.closedForm_modelKernel_center_right
  and kernel.closedForm_modelKernel_diag_ne_zero
  and kernel.closedForm_modelKernel_eq_pairBase_power
  and kernel.closedForm_modelKernel_diag_eq_diagonalBase_power
  and kernel.closedForm_modelKernel_matches_boundaryPowerLaw
  and kernel.closedForm_modelKernel_matches_globalPowerLaw
  and kernel.naturalFactorizationUsesTheseReadouts.
```

The checked constructor then produces:

```text
SelectedBallLeftNormalizedFormulaInput.ofCanonicalReadouts
SelectedBallLeftNormalizedFormulaInput.ofCanonicalCartanReadouts
SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalReadouts
SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanReadouts
kernel.toProvenancedSelectedBallLeftNormalizedSourceInput
kernel.toLeftNormalizedHermitianBallKernelSplitInput
```

These readouts keep the selected-kernel source theorem from being merely a
factorization of an abstract overlap.  It now also records that the closed-form
kernel is the selected model kernel, that the model kernel has Hermitian
symmetry, that center and diagonal normalizations match the chosen ball chart,
and that the explicit model-kernel values are the selected pair-base and
diagonal-base powers before they are compared with the FPL boundary/global
power-law branch.  The canonical real pair modulus and left-radial weight have
checked positivity/nonzero lemmas, the complex diagonal base is identified
with the positive real left-radial coordinate, the Cartan triple product has
the checked reversal-conjugation law expected of a phase source, and the
canonical phase-times-contrast factorization is checked by
`selectedBallNaturalFactorization`.  At the formula level,
`SelectedBallLeftNormalizedFormulaInput.ofCanonicalReadouts` already packages
the canonical modulus, left-radial, contrast, pair phase, and contrast profile;
`SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalReadouts` lifts the
same choice to the selected FPL branch while carrying the boundary power-law,
exponent, and dimension provenance equalities.  The `ofCanonicalCartanReadouts`
variants also fix the proposition-valued readout labels and the Cartan
triple-phase witness, leaving the branch/provenance source theorem to supply
the actual selected FPL provenance object, closed-form Euclidean-ball data,
and the kernel provenance equalities.  The preferred checked constructor
`SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanBoundaryPowerLaw`
derives the model-kernel and exponent equalities from one equality between the
closed-form Euclidean ball's `toBoundaryPowerLawKernelData` and the selected
FPL boundary power-law kernel package, leaving only that power-law-package
equality and `dimension = 2` for the kernel source.  The branch/provenance
source now also recovers the same package equality from the separate
model-kernel and exponent fields, so the package-equality source and the older
fieldwise source obligations are checked equivalent.  The stronger checked
constructor `SelectedBallLeftNormalizedBranchFormulaInput.ofCanonicalCartanBoundaryModel`
is still available when equality with the full selected boundary model,
including contact residue and deformation-constant fields, is already known.

This package equality is not cosmetic.  The current FPL provenance gives
boundary/global model-kernel agreement through equality with `P.Kernel`, but
the selected boundary exponent is only known to be nonzero; no checked FPL
theorem presently identifies it with the closed-form Euclidean-ball exponent.
Thus kernel equality alone is not enough to fill the selected power-law
package source.

If a decoder is wanted, add a second theorem choosing an explicit encoded
contrast coordinate and filling:

```text
LeftNormalizedContrastCoordinateData
```

rather than trying to force the natural scalar contrast ratio to decode two
independent real quantities.
