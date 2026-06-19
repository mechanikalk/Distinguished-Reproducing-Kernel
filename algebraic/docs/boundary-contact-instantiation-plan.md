# Boundary Contact Instantiation Plan

This note pins down the application bridge from the intrinsic algebraic `CH2`
boundary/contact spread to an existing FPL boundary scalar-obstruction layer.
The CH2 object itself is the projective-null/contact package; the FPL residue
is a downstream realization, not a definition.

Checked Lean bridge:

```text
formalization/Stage4FPLBoundaryBridge.lean
```

Concrete Heisenberg chart note:

```text
docs/heisenberg-cr-boundary-chart.md
```

Boundary source formula note:

```text
docs/heisenberg-contact-source-formulas.md
```

Verification command:

```sh
cd /Users/socrates/projects/physics/fpl
/Users/socrates/.elan/bin/lake env lean \
  /Users/socrates/projects/physics/algebraic/formalization/Stage4FPLBoundaryBridge.lean
```

Current result: succeeds.

## Algebraic Boundary Side

The raw Hermitian calculus already has the representative-level boundary
objects:

```text
RawHermitianForm.NullRepresentative
NullRepresentative.Incident
NullRepresentative.tripleProduct
NullRepresentative.crossRatio
RawHermitianForm.BoundaryContactSpread
BoundaryContactSpread.crossRatioValue
BoundaryContactSpread.tripleProductValue
BoundaryContactSpread.firstPairIncident
```

At this level a boundary contact spread consists of:

```text
null representatives xi_1, xi_2, xi_3, xi_4,
boundary incidence h(xi_i,xi_j)=0 or h(xi_i,xi_j)!=0,
boundary cross ratio X(xi_1,xi_2;xi_3,xi_4),
boundary triple product T_H(xi_1,xi_2,xi_3),
an abstract contact-residue witness.
```

This is deliberately not a real-angle substitute.  Pair quadrance is undefined
on null pairs because the diagonal denominator vanishes.

## Downstream FPL Boundary Side

The concrete FPL structures live in:

```text
/Users/socrates/projects/physics/fpl/Drk/Papers/BoundaryScalarObstruction/Basic.lean
/Users/socrates/projects/physics/fpl/Drk/Papers/NoFreeParameters/Basic.lean
```

Relevant structures:

```text
BoundaryScalarObstruction.StandardContactVolumeData
BoundaryScalarObstruction.BoundaryContactVolumeNormalization
BoundaryScalarObstruction.BoundaryContactResidue
NoFreeParameters.ScalarOnlyObstruction
```

Important fields and accessors:

```text
StandardContactVolumeData.boundaryCarrier
StandardContactVolumeData.volumeDensity
StandardContactVolumeData.totalVolume
StandardContactVolumeData.totalVolume_ne_zero

BoundaryContactVolumeNormalization.coefficient
BoundaryContactVolumeNormalization.coefficient_ne_zero
BoundaryContactVolumeNormalization.standardContactVolume
BoundaryContactVolumeNormalization.storedStandardContactVolumeData

BoundaryContactResidue.angularData
BoundaryContactResidue.contactVolume
BoundaryContactResidue.IsScalar
BoundaryContactResidue.HasNonRadialWitness
BoundaryContactResidue.HasStandardContactVolume
BoundaryContactResidue.hasStandardContactVolume
BoundaryContactResidue.storedStandardContactVolumeData
BoundaryContactResidue.storedStandardContactVolumeData_totalVolume_ne_zero
BoundaryContactResidue.contactVolume_coefficient_ne_zero

ScalarOnlyObstruction.boundaryResidue_scalar
ScalarOnlyObstruction.noNonRadialBoundaryResidue
```

## Checked Bridge Object

The new checked bridge is:

```text
BoundaryContactSpreadFPLBridge
```

It packages:

```text
contactResidue :
  BoundaryScalarObstruction.BoundaryContactResidue P

contactResidue_isStandard :
  contactResidue.HasStandardContactVolume

standardContactVolume :
  BoundaryScalarObstruction.StandardContactVolumeData P

standardContactVolume_eq :
  contactResidue.storedStandardContactVolumeData = standardContactVolume

coefficient_ne_zero :
  contactResidue.contactVolume.coefficient != 0
```

The checked constructor is:

```text
BoundaryContactSpreadFPLBridge.fromResidue
```

The checked consequences are:

```text
BoundaryContactSpreadFPLBridge.standardContactVolume_totalVolume_ne_zero
BoundaryContactSpreadFPLBridge.residue_isScalar_of_scalarOnly
BoundaryContactSpreadFPLBridge.noNonRadialResidue_of_scalarOnly
```

This means a downstream FPL boundary layer can realize the intrinsic CH2
contact-spread witness by a concrete BSO contact residue carrying standard
contact volume and nonzero leading coefficient.

The checked chart interface is:

```text
BoundaryChartToFPL
```

It packages:

```text
projectivizedNullBoundary
contactResidue
bridge
chart : projectivizedNullBoundary -> contactResidue.angularData.point
boundaryCrossRatio
boundaryTripleProduct
angularFactorFromCrossRatio
angularFactorFromTriple
crossRatio_angularFactor_compatible
triple_angularFactor_compatible
chart_hits_standard_contact_volume
```

Checked accessors/consequences:

```text
BoundaryChartToFPL.toBridge
BoundaryChartToFPL.bridge_has_standard_contact_volume
BoundaryChartToFPL.standardContactVolume_totalVolume_ne_zero
BoundaryChartToFPL.contactVolume_coefficient_ne_zero
BoundaryChartToFPL.residue_isScalar_of_scalarOnly
BoundaryChartToFPL.noNonRadialResidue_of_scalarOnly
```

This turns the previous vague "boundary chart pending" item into a concrete
Lean application target: instantiate `projectivizedNullBoundary` with the
selected `P(V_0)` and prove the compatibility fields from the Heisenberg/CR
boundary model.

The specialized Heisenberg target is now also checked as a data interface:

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
HeisenbergCRBoundaryChartData
HeisenbergCRBoundaryChartData.toBoundaryChartToFPL
StandardHeisenbergCRBoundaryChartInput
StandardHeisenbergCRBoundaryChartInput.toHeisenbergCRBoundaryChartData
StandardHeisenbergCRBoundaryChartInput.toBoundaryChartToFPL
```

Here `HeisenbergBoundaryPoint` is `(C x R) union {infinity}`.  The standard
finite lift is

```text
(zeta,t) |-> ((-|zeta|^2 + i t)/2, zeta, 1),
```

and the point at infinity lifts to `(1,0,0)`.  The nullity of these lifts is
now checked for the Siegel form

```text
H(Z,W) = Z_0 conjugate(W_2)
       + Z_1 conjugate(W_1)
       + Z_2 conjugate(W_0).
```

The finite pair kernel and the finite/infinity pairings are also checked.  For
finite points `p=(zeta,t)` and `q=(eta,s)`,

```text
H(hat_xi(p),hat_xi(q))
  =
  zeta conjugate(eta)
  - (|zeta|^2 + |eta|^2)/2
  + i (t-s)/2.
```

This is the formula that feeds boundary cross-ratio and triple-product
readouts in the Heisenberg chart.

The cross-ratio and triple-product readouts are now concrete Lean definitions:

```text
standardHeisenbergBoundaryCrossRatio
standardHeisenbergBoundaryTripleProduct
```

The standard input constructor fills `HeisenbergCRBoundaryChartData` from these
readouts and the checked null-lift theorem.  The remaining FPL angular-factor
and contact-volume compatibility fields are collected in a stronger source
target.

The stronger source target is now:

```text
HeisenbergContactAngularSourceInput
```

It records the source chart, the FPL angular-factor compatibility proofs, an
equivalence from `contactResidue.angularData.point` to the stored
`StandardContactVolumeData.boundaryCarrier`, and the density identity
identifying the charted stored volume density with the Heisenberg
`theta wedge dtheta` density.  Its checked constructors fill
`StandardHeisenbergCRBoundaryChartInput`, `HeisenbergCRBoundaryChartData`, and
`BoundaryChartToFPL`.

The preferred selected-branch constructor is:

```text
SelectedHeisenbergContactAngularFormulaInput
```

It takes `FPLSelectedCH2BranchProvenance` as the single source of the selected
contact residue and `BoundaryContactSpreadFPLBridge`, then constructs
`HeisenbergContactAngularSourceInput` and
`NaturalHeisenbergContactAngularSourceInput`.  Thus the remaining source
theorem only has to prove the chart, angular-factor, carrier-equivalence, and
contact-density fields against that selected branch.

## Instantiation Theorem Target

The eventual quotient-level theorem should have this shape:

```text
HermitianBoundaryContactSpread.instantiatesFPLResidue
```

Inputs:

```text
1. a selected CH2 Hermitian branch,
2. null projective boundary representatives,
3. a boundary chart from P(V_0) to the BSO boundary carrier,
4. cross-ratio denominator nonvanishing,
5. contact-volume normalization data,
6. a BSO contact residue associated to the boundary chart.
```

Output:

```text
BoundaryContactSpreadFPLBridge P
BoundaryChartToFPL P
```

and, after quotienting, a downstream comparison theorem may say that this FPL
bridge realizes the intrinsic CH2 contact-spread package.  It should not be
read as a replacement definition for the CH2 witness:

```text
BoundaryContactSpreadFPLBridge realizes BoundaryContactSpread.contactResidueWitness
```

## Compatibility Obligations

The missing geometry is not the FPL residue vocabulary.  That is now checked.
The remaining geometry is the contact chart and compatibility map:

```text
boundaryChart :
  P(V_0) -> BoundaryContactResidue.angularData.point

radius_compatibility :
  Heisenberg/contact radius agrees with the BSO radius field

factor_compatibility :
  boundary cross-ratio/triple-phase readout agrees with the BSO angular factor

contact_volume_compatibility :
  theta wedge dtheta normalization agrees with StandardContactVolumeData
```

Over `C`, this should be implemented using the Heisenberg/CR boundary model.
In a finite Hermitian analogue, the same slot should be replaced by the
Hermitian unital/incidence design and its counting normalization.

## Scalar-Only Guardrail

`ScalarOnlyObstruction` does not erase the boundary calculus.  It says that
arbitrary boundary/contact residues left by forbidden deformation factors must
be scalar.  The contact spread remains the standardized null/contact observable
that records which residue channel is being tested.

Thus the role split is:

```text
BoundaryContactSpread:
  algebraic observable on P(V_0)

BoundaryContactResidue:
  FPL/BSO residue channel and contact-volume normalization

ScalarOnlyObstruction:
  theorem-level rule excluding non-radial deformation residues
```

That separation is essential for DRK: it lets the boundary remain CR/contact
native while still enforcing the FPL no-free-boundary-deformation result.
