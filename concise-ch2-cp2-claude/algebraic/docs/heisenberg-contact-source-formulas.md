# Heisenberg Contact Source Formulas

This note records the analytic candidate formulas for the boundary source
target.

The checked Lean target is:

```text
HeisenbergContactAngularSourceInput
NaturalHeisenbergContactAngularSourceInput
SelectedHeisenbergContactAngularFormulaInput
```

The point of this note is to separate the standard Heisenberg/CR formulas,
which are already fixed in the algebraic chart, from the FPL source theorem
that still has to identify the stored angular factor and contact-volume
density for the selected branch.

## 1. Boundary Lift

Use the Siegel Hermitian form

```text
H(Z,W) = Z_0 conjugate(W_2)
       + Z_1 conjugate(W_1)
       + Z_2 conjugate(W_0)
```

on `C^3`.  The finite Heisenberg boundary point is

```text
p = (zeta,t) in C x R.
```

The standard null lift is

```text
xi_hat(zeta,t)
  =
  ((-|zeta|^2 + i t)/2, zeta, 1),
```

and the point at infinity lifts to

```text
xi_hat(infinity) = (1,0,0).
```

The nullity of both finite and infinite lifts is checked in Lean as:

```text
standardFiniteHeisenbergLift_null
standardHeisenbergLift_infinity_null
standardHeisenbergLift_null
```

Thus the selected source theorem should instantiate the projectivized null
boundary by the one-point compactified Heisenberg boundary:

```text
partial CH2 = P(V_0) ~= (C x R) union {infinity}.
```

## 2. Pair Kernel

For finite points

```text
p = (zeta,t),    q = (eta,s),
```

the lift pairing is

```text
H(xi_hat(p),xi_hat(q))
  =
  zeta conjugate(eta)
  - (|zeta|^2 + |eta|^2)/2
  + i (t-s)/2.
```

Equivalently,

```text
H(xi_hat(p),xi_hat(q))
  =
  -1/2 *
  ( |zeta-eta|^2
    - i (t-s + 2 Im(zeta conjugate(eta))) ).
```

The checked Lean formula is:

```text
standardFiniteHeisenbergLift_pair
```

The standard Siegel form and its boundary pairing are now also checked to be
Hermitian:

```text
standardSiegelHermitian_conj_symm
standardHeisenbergPairing_conj_symm
```

The finite/infinity pairings are checked as:

```text
standardHeisenbergLift_infinity_pair_left
standardHeisenbergLift_infinity_pair_right
standardHeisenbergPairing_self
```

This complex pair kernel is the boundary replacement for a real angular
separation.  Its real part records horizontal separation; its imaginary part
records the Heisenberg contact displacement.

The finite kernel also has CH2-native affine covariance laws.  Finite
Heisenberg left translations and unit horizontal rotations preserve it,
Heisenberg dilation by `r` scales it by `r^2`, and the assembled finite
similarity package scales it by the same `r^2` factor:

```text
standardFiniteHeisenbergPairKernel_leftTranslate
standardFiniteHeisenbergPairKernel_rotate
standardFiniteHeisenbergPairKernel_dilation
standardFiniteHeisenbergPairKernel_similarity
```

Consequently the affine similarity package also has checked finite invariant
laws:

```text
standardHeisenbergBoundaryCrossRatio_finite_similarity
standardHeisenbergBoundaryTripleProduct_finite_similarity
standardHeisenbergBoundaryCrossRatio_infinity_first_similarity
standardHeisenbergBoundaryTripleProduct_infinity_left_similarity
standardHeisenbergSimilarityCompactifiedContactMap_crossRatio_finite
standardHeisenbergSimilarityCompactifiedContactMap_crossRatio_infinity_first
standardHeisenbergSimilarityCompactifiedContactMap_tripleProduct_finite
standardHeisenbergSimilarityCompactifiedContactMap_tripleProduct_infinity_left
```

## 3. Cross Ratio And Triple Product

For boundary lifts with nonzero denominator, use

```text
X(a,b;c,d)
  =
  H(c,a) H(d,b)
  /
  (H(d,a) H(c,b)).
```

For triples, use

```text
T(a,b,c)
  =
  -H(a,b) H(b,c) H(c,a).
```

The standard Heisenberg chart readouts are fixed in Lean as:

```text
standardHeisenbergBoundaryCrossRatio
standardHeisenbergBoundaryTripleProduct
standardHeisenbergBoundaryTripleProduct_infinity_left
standardHeisenbergBoundaryCrossRatio_infinity_first
standardHeisenbergBoundaryCrossRatioULift
standardHeisenbergBoundaryTripleProductULift
standardHeisenbergContactVolumeDensityCandidateULift
```

The two infinity identities are useful normalization checks: placing the first
triple point at infinity reduces the Cartan product to `-H(p,q)`, and placing
the first cross-ratio point at infinity reduces the cross-ratio to a quotient
of two finite Heisenberg pairings.

The selected boundary source must not redefine the FPL angular factor
arbitrarily.  It must prove compatibility between the stored FPL angular
factor and these cross-ratio/triple-product readouts:

```text
crossRatio_angularFactor_compatible
triple_angularFactor_compatible
```

After filling the source, the checked consequences are:

```text
HeisenbergContactAngularSourceInput.boundaryCrossRatio_eq_standard
HeisenbergContactAngularSourceInput.boundaryTripleProduct_eq_standard
HeisenbergContactAngularSourceInput.crossRatio_angularFactor_compatible_readout
HeisenbergContactAngularSourceInput.triple_angularFactor_compatible_readout
```

## 4. Contact Form And Density

On the finite chart, use the standard contact form

```text
theta = dt + 2 Im(conjugate(zeta) d zeta).
```

Writing `zeta = x + i y`, this is

```text
theta = dt + 2 (x dy - y dx).
```

Then

```text
d theta = 4 dx wedge dy,
```

and, with the orientation convention `dt wedge dx wedge dy`,

```text
theta wedge d theta = 4 dt wedge dx wedge dy.
```

Changing the orientation convention changes the sign, not the nonzero contact
volume class.  The FPL source theorem should therefore state its orientation
choice explicitly.

The corresponding Lean source fields are:

```text
contactCarrierEquiv
heisenbergContactVolumeDensity
chart_contactVolumeDensity_eq
```

The checked Lean contact-form calculation is:

```text
RealThreeOneForm
RealThreeTwoForm
standardFiniteHeisenbergContactForm
standardFiniteHeisenbergLeftTranslate
standardFiniteHeisenbergLeftTranslateContactPullback
standardFiniteHeisenbergContactForm_leftTranslate_pullback
standardFiniteHeisenbergRotate
standardFiniteHeisenbergRotateContactPullback
standardFiniteHeisenbergContactForm_rotate_pullback
standardFiniteHeisenbergDilation
standardFiniteHeisenbergDilationContactPullback
standardFiniteHeisenbergContactForm_dilation_pullback
standardFiniteHeisenbergContactFormExteriorDerivative
standardFiniteHeisenbergDilationContactFormExteriorDerivativePullback
standardFiniteHeisenbergContactFormExteriorDerivative_dilation_pullback
standardFiniteHeisenbergContactForm_wedge_dtheta_coeff
standardFiniteHeisenbergContactVolumeDensity
standardFiniteHeisenbergContactVolumeDensity_eq_wedge_coeff
standardFiniteHeisenbergContactVolumeDensity_leftTranslate
standardFiniteHeisenbergContactVolumeDensity_rotate
standardFiniteHeisenbergContactVolumeCoeff_dilation_pullback
FiniteHeisenbergContactConformalMap
FiniteHeisenbergContactConformalMap.pullbackTopCoeff_eq_weight_sq_density
FiniteHeisenbergContactConformalMap.formalComposite
standardFiniteHeisenbergLeftTranslateContactConformalMap
standardFiniteHeisenbergRotateContactConformalMap
standardFiniteHeisenbergDilationContactConformalMap
CompactifiedHeisenbergContactConformalMap
CompactifiedHeisenbergContactConformalMap.finitePullbackTopCoeff_eq_weight_sq_density
standardHeisenbergLeftTranslateCompactifiedContactMap
standardHeisenbergRotateCompactifiedContactMap
standardHeisenbergDilationCompactifiedContactMap
PartialFiniteHeisenbergContactConformalMap
PartialFiniteHeisenbergContactConformalMap.pullbackTopCoeff_eq_weight_sq_density
FiniteHeisenbergContactConformalMap.toPartial
CompactifiedHeisenbergContactChartTransition
CompactifiedHeisenbergContactChartTransition.finitePullbackTopCoeff_eq_weight_sq_density
CompactifiedHeisenbergContactChartTransition.densityCandidate_finite_on_domain
CompactifiedHeisenbergContactConformalMap.toChartTransition
CompactifiedHeisenbergSecondChartContactData
CompactifiedHeisenbergSecondChartContactData.omittedPole_maps_to_infinity
standardFiniteHeisenbergInversion
standardFiniteHeisenbergInversionWeight
standardFiniteHeisenbergInversionPartialContactConformalMap
standardHeisenbergInversionBoundaryMap
standardHeisenbergInversionChartTransition
standardHeisenbergInversionSecondChartContactData
standardFiniteHeisenbergInversionProjectiveScalar
standardFiniteHeisenbergInversionProjectiveScalar_ne_zero
standardFiniteHeisenbergInversion_normSq
standardFiniteHeisenbergInversion_horizontal_eq_scalar_mul
standardFiniteHeisenbergInversionProjectiveScalar_mul_lift_zero
standardFiniteHeisenbergInversion_lift_zero_eq_scalar
standardFiniteHeisenbergInversion_lift_eq_scalar_siegelSwap
standardFiniteHeisenbergInversion_projectivelyEquivalent_siegelSwap
standardFiniteHeisenbergInversion_pullbackTopCoeff
standardSiegelCoordinateSwap
standardSiegelCoordinateSwap_isometry
standardSiegelCoordinateSwap_infinity_eq_zero
standardSiegelCoordinateSwap_zero_eq_infinity
standardHeisenbergContactVolumeDensityCandidate
standardHeisenbergContactVolumeDensityCandidate_finite
standardHeisenbergContactVolumeDensityCandidate_infinity
standardHeisenbergContactVolumeDensityCandidate_compactified_finite
standardHeisenbergContactVolumeDensityCandidate_compactified_infinity
```

The intended finite-chart density candidate is:

```text
heisenbergContactVolumeDensity(zeta,t) = 4
```

relative to the orientation `dt dx dy`.  The checked compactified candidate
leaves the value at infinity as an explicit parameter.  The source theorem has
to choose that value according to the compactification convention supplied by
the selected FPL boundary carrier.  A chartwise finite-density proof is not by
itself a global compactified-volume proof.

The finite-chart contact form is now also checked to be invariant under
finite Heisenberg left translation.  For

```text
g = (a+ib,c),    p = (x+iy,t),
```

the convention is

```text
g * p = (a+x + i(b+y), c+t+2(bx-ay)).
```

With this sign convention, the pullback of
`theta = dt + 2(x dy - y dx)` by left translation is exactly `theta`.

The finite-chart contact form is also checked to be invariant under unit
horizontal rotations

```text
(x,y,t) -> (c x - s y, s x + c y, t),    c^2+s^2=1.
```

The checked pullback theorem is:

```text
standardFiniteHeisenbergContactForm_rotate_pullback
```

The finite-chart contact form is checked to transform conformally under
Heisenberg dilations:

```text
(x,y,t) -> (r x, r y, r^2 t).
```

The checked formulas are:

```text
standardFiniteHeisenbergContactForm_dilation_pullback
standardFiniteHeisenbergContactFormExteriorDerivative_dilation_pullback
standardFiniteHeisenbergContactVolumeCoeff_dilation_pullback
```

They state `delta_r^* theta = r^2 theta`, `delta_r^* dtheta = r^2 dtheta`,
and top contact-volume coefficient scaling by `r^4`.

These finite-chart laws are also collected in the checked
`FiniteHeisenbergContactConformalMap` package.  Its general theorem says that
a constant contact weight `w` scales the top contact coefficient by `w^2`; the
translation and unit-rotation packages have weight `1`, and the dilation
package has weight `r^2`.

The affine maps are also extended to the one-point compactification by fixing
`infinity`.  The checked compactified package states that finite points remain
finite, the finite pullback coefficient obeys the same weight-squared law, and
the explicit density convention at `infinity` is preserved.

The core now also has the correct second-chart overlap interface for
inversion-style formulas.  Unlike affine maps, an inversion overlap is partial
in the finite chart and generally has a pointwise contact weight.  The checked
`PartialFiniteHeisenbergContactConformalMap` and
`CompactifiedHeisenbergContactChartTransition` packages record this local law:
on the finite overlap,

```text
pullback(theta wedge dtheta)
  = weight(p)^2 * theta wedge dtheta,
```

and a distinguished omitted source pole maps to a target pole.  The specialized
`CompactifiedHeisenbergSecondChartContactData` states the inversion-style
case where the omitted pole maps to `infinity`.

The standard inversion package now fills this interface on the punctured finite
chart.  For `zeta=x+iy`, `r=x^2+y^2`, and `D=r^2+t^2`, the finite coordinate
formula is:

```text
x' = 2(-r x + t y)/D,
y' = 2(-t x - r y)/D,
t' = -4t/D.
```

The compactified boundary map sends the finite origin to `infinity` and sends
`infinity` to the finite origin.  Its checked pointwise contact-volume law is:

```text
pullback(theta wedge dtheta)
  =
  (4 / D)^2 * theta wedge dtheta.
```

The coordinate inversion is now checked to be exactly the projective Siegel
coordinate swap `(Z_0,Z_1,Z_2) -> (Z_2,Z_1,Z_0)` on punctured finite null
lifts.  The proof records the scalar, its nonzero proof, the horizontal
coordinate identity, the zero-coordinate identity, and the final projective
equivalence.  The same core also checks the pole and involution laws:

```text
standardFiniteHeisenbergInversionDenominator_eq_zero_iff
standardFiniteHeisenbergInversionDenominator_ne_zero_of_ne_zero
standardFiniteHeisenbergRadiusSq_inversion
standardFiniteHeisenbergInversionDenominator_inversion
standardFiniteHeisenbergInversionDenominator_inversion_ne_zero
standardFiniteHeisenbergInversion_involutive
standardFiniteHeisenbergPairKernel_inversion
standardFiniteHeisenbergPairKernel_inversion_zero_right
standardFiniteHeisenbergPairKernel_inversion_zero_left
standardHeisenbergBoundaryCrossRatio_finite_inversion
standardFiniteHeisenbergInversionTripleScale_eq_normProduct
standardHeisenbergBoundaryTripleProduct_finite_inversion
standardHeisenbergInversionBoundaryMap_finite
standardHeisenbergInversionBoundaryMap_crossRatio_finite
standardHeisenbergInversionBoundaryMap_tripleProduct_finite
standardHeisenbergInversionBoundaryMap_crossRatio_infinity_first
standardHeisenbergInversionBoundaryMap_tripleProduct_infinity_left
standardHeisenbergInversionBoundaryMap_involutive
```

After filling the source, the checked accessors are:

```text
HeisenbergContactAngularSourceInput.contactVolumeDensity_eq
HeisenbergContactAngularSourceInput.bridge_standardContactVolume_boundaryCarrier_eq
NaturalHeisenbergContactAngularSourceInput.contactVolumeDensity_eq_standard
NaturalHeisenbergContactAngularSourceInput.finite_contactVolumeDensity_eq_four
NaturalHeisenbergContactAngularSourceInput.infinity_contactVolumeDensity_eq
SelectedHeisenbergContactAngularFormulaInput.ofCanonicalReadoutLabels
SelectedHeisenbergContactAngularFormulaInput.toNaturalHeisenbergContactAngularSourceInput
SelectedHeisenbergContactAngularFormulaInput.source_contactResidue_eq_selected
SelectedHeisenbergContactAngularFormulaInput.sourceBridge_contactResidue_eq_selected
SelectedHeisenbergContactAngularFormulaInput.finite_contactVolumeDensity_eq_four
SelectedHeisenbergContactAngularFormulaInput.chart_is_projectivized_standardLift_readout
SelectedHeisenbergContactAngularFormulaInput.crossRatio_uses_standardPairing_readout
SelectedHeisenbergContactAngularFormulaInput.tripleProduct_uses_standardPairing_readout
SelectedHeisenbergContactAngularFormulaInput.angularFactor_is_standardBoundaryInvariant_readout
SelectedHeisenbergContactAngularFormulaInput.contactCarrierEquiv_matches_standardContactVolume_readout
SelectedHeisenbergContactAngularFormulaInput.contactDensity_is_theta_wedge_dtheta_readout
SelectedHeisenbergContactAngularFormulaInput.boundaryCrossRatio_eq_standard
SelectedHeisenbergContactAngularFormulaInput.boundaryTripleProduct_eq_standard
```

The finite pair kernel now has its own checked name:

```text
standardFiniteHeisenbergPairKernel
standardFiniteHeisenbergLift_pairKernel
standardFiniteHeisenbergPairKernel_leftTranslate
standardFiniteHeisenbergPairKernel_rotate
standardFiniteHeisenbergPairKernel_dilation
standardFiniteHeisenbergPairKernel_similarity
standardHeisenbergBoundaryCrossRatio_finite_similarity
standardHeisenbergBoundaryTripleProduct_finite_similarity
standardHeisenbergBoundaryCrossRatio_infinity_first_similarity
standardHeisenbergBoundaryTripleProduct_infinity_left_similarity
standardHeisenbergSimilarityCompactifiedContactMap_crossRatio_finite
standardHeisenbergSimilarityCompactifiedContactMap_crossRatio_infinity_first
standardHeisenbergSimilarityCompactifiedContactMap_tripleProduct_finite
standardHeisenbergSimilarityCompactifiedContactMap_tripleProduct_infinity_left
standardHeisenbergPairing_finiteKernel
standardHeisenbergBoundaryTripleProduct_infinity_left_finiteKernel
standardHeisenbergBoundaryCrossRatio_infinity_first_finiteKernel
```

At Stage 5 these are exposed as:

```text
SelectedCH2ClosureCalculusSourceTheoremInput.boundaryTripleProduct_infinity_left_finiteKernel
SelectedCH2ClosureCalculusSourceTheoremInput.boundaryCrossRatio_infinity_first_finiteKernel
```

The canonical-label constructor fixes the qualitative readout propositions for
the standard null lift, standard-pairing cross-ratio and triple product,
angular-factor compatibility, contact-carrier equivalence, and compactified
`theta wedge dtheta` density.  The selected boundary source theorem still has
to supply the actual chart into the FPL angular carrier, the two angular
compatibility proofs, the carrier equivalence, the chosen infinity density,
and the density equality.

## 5. Preferred Source Theorem Shape

The preferred selected-boundary source theorem should now prove the sharper
selected formula target:

```text
exists boundary : SelectedHeisenbergContactAngularFormulaInput P,
  boundary.chart xi =
    selected_FPL_angular_chart(projectivize (standardHeisenbergLift xi))
  and boundary.provenance = selected_provenance
  and boundary.chart_contactVolumeDensity_eq.
```

This target then produces:

```text
SelectedHeisenbergContactAngularFormulaInput.toNaturalHeisenbergContactAngularSourceInput
```

The selected contact residue, selected bridge, and compactified standard
density candidate are filled by construction from the selected provenance and
`infinityDensity`; they no longer have to be restated as independent source
hypotheses.

The theorem must also identify:

```text
contactResidue :
  BoundaryScalarObstruction.BoundaryContactResidue P

contactCarrierEquiv :
  contactResidue.angularData.point
    ~= contactResidue.storedStandardContactVolumeData.boundaryCarrier
```

The natural wrapper also records proposition-valued obligations that the chart
is the projectivized standard lift, the cross-ratio and triple-product channels
use the standard Hermitian pairing, the angular factor is sourced from those
standard boundary invariants, and the contact density is the analytic
`theta wedge dtheta` density.  This is exactly the remaining analytic/CR input
for the boundary part of the selected `CH2` closure calculus.
