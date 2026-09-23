# Heisenberg/CR Boundary Chart for the CH2 Closure Calculus

This note fixes the standard Heisenberg/CR chart for the projectivized null
boundary `P(V_0)` of complex hyperbolic two-space.

The companion source formula note is:

```text
docs/heisenberg-contact-source-formulas.md
```

The goal is not to replace the projective null boundary by coordinates.  The
goal is to give the standard coordinate chart used to compute intrinsic
projective-null, cross-ratio, triple-phase, and contact-volume data.  Downstream
application notes may compare these CH2 readouts with FPL carriers, but the
chart itself is a CH2 construction.

## 1. Siegel Hermitian Convention

Use homogeneous coordinates

```text
Z = (Z_0, Z_1, Z_2) in C^3
```

and the Siegel Hermitian form

```text
H(Z,W) = Z_0 conjugate(W_2)
       + Z_1 conjugate(W_1)
       + Z_2 conjugate(W_0).
```

Its matrix is

```text
[[0,0,1],
 [0,1,0],
 [1,0,0]],
```

which has signature `(2,1)` after the usual complex-hyperbolic sign
convention.  The null boundary is

```text
partial CH2 = P({Z != 0 : H(Z,Z)=0}).
```

The corresponding checked Lean names are:

```text
HeisenbergBoundaryPoint
standardSiegelHermitian
standardFiniteHeisenbergLift
standardHeisenbergLift
standardFiniteHeisenbergLift_null
standardHeisenbergLift_infinity_null
standardHeisenbergLift_null
standardFiniteHeisenbergLift_pair
standardHeisenbergLift_infinity_pair_left
standardHeisenbergLift_infinity_pair_right
standardHeisenbergPairing
standardHeisenbergBoundaryCrossRatio
standardHeisenbergBoundaryTripleProduct
standardFiniteHeisenbergContactVolumeDensity
standardHeisenbergContactVolumeDensityCandidate
StandardHeisenbergCRBoundaryChartInput
HeisenbergCRBoundaryChartData
```

in

```text
formalization/Stage4FPLBoundaryBridge.lean
```

## 2. Heisenberg Lift

The finite Heisenberg boundary is `C x R`, with coordinate `(zeta,t)`.
The standard null lift is

```text
hat_xi(zeta,t)
  =
  ((-|zeta|^2 + i t)/2, zeta, 1).
```

The point at infinity is

```text
hat_xi(infinity) = (1,0,0).
```

Nullity is immediate:

```text
H(hat_xi(zeta,t), hat_xi(zeta,t))
  =
  (-|zeta|^2 + i t)/2
  + |zeta|^2
  + (-|zeta|^2 - i t)/2
  =
  0.
```

and

```text
H((1,0,0),(1,0,0)) = 0.
```

Thus

```text
(C x R) union {infinity} -> P(V_0)
```

is the standard Heisenberg chart for the projectivized null cone.

## 3. Pair Kernel on the Boundary

For finite points

```text
p = (zeta,t),   q = (eta,s),
```

the Hermitian pairing of lifts is

```text
H(hat_xi(p),hat_xi(q))
  =
  zeta conjugate(eta)
  - (|zeta|^2 + |eta|^2)/2
  + i (t-s)/2.
```

Equivalently,

```text
H(hat_xi(p),hat_xi(q))
  =
  -1/2 *
  ( |zeta-eta|^2
    - i (t-s + 2 Im(zeta conjugate(eta))) ).
```

The complex expression

```text
D_H(p,q)
  =
  |zeta-eta|^2
  - i (t-s + 2 Im(zeta conjugate(eta)))
```

is the boundary kernel behind the Cygan/Koranyi gauge.  It is the correct
replacement for a real boundary angle: it contains both horizontal separation
and contact phase.

The raw finite-pair formula is checked in Lean as

```text
standardFiniteHeisenbergLift_pair
```

and the infinity pairings are checked as

```text
standardHeisenbergLift_infinity_pair_left
standardHeisenbergLift_infinity_pair_right
```

The incidence/nonincidence condition used by boundary cross ratios is simply

```text
H(hat_xi(p),hat_xi(q)) = 0
```

or its negation.  The finite formula shows explicitly which Heisenberg pairs
make the projective pairing vanish.

## 4. Boundary Cross Ratio

For four boundary points with nonzero denominator, define

```text
X(xi_1,xi_2;xi_3,xi_4)
  =
  H(xi_3,xi_1) H(xi_4,xi_2)
  /
  (H(xi_4,xi_1) H(xi_3,xi_2)).
```

This is the same Hermitian cross ratio already checked at the representative
and quotient layers.  The Heisenberg chart supplies a concrete finite formula
by substituting the pair kernel above.

The concrete readout is now fixed in Lean as

```text
standardHeisenbergBoundaryCrossRatio
```

and its universe-lifted chart-interface version is

```text
standardHeisenbergBoundaryCrossRatioULift.
```

The downstream application compatibility obligation is:

```text
angularFactorFromCrossRatio xi eta
  ->
contactResidue.angularData.factor (chart xi)
  =
contactResidue.angularData.factor (chart eta).
```

In words: when the projective boundary cross-ratio readout identifies the same
stored angular residue class in a downstream application carrier, that carrier's
angular factor agrees.

## 5. Boundary Triple Phase

For three boundary points,

```text
T_H(xi_1,xi_2,xi_3)
  =
  -H(xi_1,xi_2) H(xi_2,xi_3) H(xi_3,xi_1).
```

Its phase is the Cartan-angular-invariant type readout.  The algebraic
primitive is still `T_H` modulo norm scalars; the analytic `arg` is only a
complex-field readout.

The concrete readout is fixed in Lean as

```text
standardHeisenbergBoundaryTripleProduct
```

and its universe-lifted chart-interface version is

```text
standardHeisenbergBoundaryTripleProductULift.
```

The downstream chart compatibility obligation is:

```text
angularFactorFromTriple xi eta zeta
  ->
contactResidue.angularData.factor (chart xi)
  =
contactResidue.angularData.factor (chart zeta).
```

This is deliberately stated as a compatibility theorem, not as an arbitrary
definition of an application-side angular factor.

## 6. Contact Form and Volume Normalization

On the finite Heisenberg chart, use the standard contact form

```text
theta = dt + 2 Im(conjugate(zeta) d zeta).
```

The contact volume class is represented by

```text
theta wedge d theta.
```

A downstream boundary scalar-obstruction layer may store this information
abstractly as

```text
StandardContactVolumeData.boundaryCarrier
StandardContactVolumeData.volumeDensity
StandardContactVolumeData.totalVolume
```

and a nonzero leading coefficient in

```text
BoundaryContactVolumeNormalization.coefficient.
```

The checked bridge already proves that a `BoundaryContactResidue` exposes
nonzero standard total volume and nonzero leading coefficient.  The analytic
work left for the Heisenberg chart is to prove that the above `theta wedge
dtheta` normalization is the stored standard contact volume for the selected
branch.  This storage comparison is not part of the CH2 definition.

## 7. Lean Instance Shape

The concrete theorem target is now:

```text
HeisenbergCRBoundaryChartData.toBoundaryChartToFPL
```

Inputs:

```text
1. the standard lift from (C x R) union {infinity} to null vectors in C^3,
2. the Siegel Hermitian form,
3. proof that every lift is null,
4. boundary cross-ratio and triple-product readouts from the lift,
5. a chart into contactResidue.angularData.point,
6. compatibility with the stored downstream angular factor,
7. standard contact-volume identification.
```

Output:

```text
BoundaryChartToFPL P
```

The standard constructor target is:

```text
StandardHeisenbergCRBoundaryChartInput.toHeisenbergCRBoundaryChartData
StandardHeisenbergCRBoundaryChartInput.toBoundaryChartToFPL
```

It fills the lift, Hermitian form, nullity, boundary cross-ratio, and boundary
triple-product fields from the standard formulas.  The remaining input fields
are exactly the downstream angular-factor and contact-volume compatibility
proofs.

The stronger checked source target is:

```text
HeisenbergContactAngularSourceInput.toBoundaryChartToFPL
```

It adds the missing contact-volume comparison data:

```text
contactCarrierEquiv :
  contactResidue.angularData.point
    ~= contactResidue.storedStandardContactVolumeData.boundaryCarrier

heisenbergContactVolumeDensity :
  ULift HeisenbergBoundaryPoint -> R

chart_contactVolumeDensity_eq :
  stored volume density at the charted point
    = heisenberg theta wedge dtheta density.
```

The finite-chart density coefficient from the standard contact form is now
named in Lean as:

```text
standardFiniteHeisenbergContactVolumeDensity
standardHeisenbergContactVolumeDensityCandidate_finite
```

Checked consequences:

```text
HeisenbergContactAngularSourceInput.contactVolumeDensity_eq
HeisenbergContactAngularSourceInput.crossRatio_angularFactor_compatible_readout
HeisenbergContactAngularSourceInput.triple_angularFactor_compatible_readout
HeisenbergContactAngularSourceInput.boundaryCrossRatio_eq_standard
HeisenbergContactAngularSourceInput.boundaryTripleProduct_eq_standard
SelectedHeisenbergContactAngularFormulaInput.toNaturalHeisenbergContactAngularSourceInput
```

Thus the boundary gap is now localized to supplying the source chart, the
stored angular-factor compatibility proofs, and the density identity for the
standard Heisenberg contact volume.  The preferred selected-branch target is
`SelectedHeisenbergContactAngularFormulaInput`, which supplies the selected
contact residue and bridge from `FPLSelectedCH2BranchProvenance`.

This is the concrete version of the previously open statement:

```text
P(V_0) -> BoundaryContactResidue.angularData.point.
```

The remaining proof is analytic/CR geometric; the type of theorem and all
FPL-side bridge consequences are now checked.  The standard null-lift
calculation is checked in Lean as `standardHeisenbergLift_null`, the finite
pair kernel is checked as `standardFiniteHeisenbergLift_pair`, and the standard
cross-ratio/triple readouts are fixed by checked definitions; the remaining
analytic tasks are the contact-volume identification and the FPL angular-factor
compatibility proofs.
