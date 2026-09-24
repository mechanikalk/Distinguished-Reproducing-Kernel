# Selected Boundary Source Obstruction

Audit date: 2026-05-26.

This note records why the selected Heisenberg/contact boundary source is still
a real source theorem and not a definitional construction from the existing FPL
records.

## Checked FPL Records

The FPL boundary scalar-obstruction layer stores contact data in the following
abstract records:

```text
BoundaryAngularData
StandardContactVolumeData
BoundaryContactVolumeNormalization
BoundaryContactResidue
BoundaryBergmanPowerLawModel
```

The relevant fields are:

```text
BoundaryAngularData.point
BoundaryAngularData.radius
BoundaryAngularData.factor

StandardContactVolumeData.boundaryCarrier
StandardContactVolumeData.volumeDensity
StandardContactVolumeData.totalVolume

BoundaryContactResidue.angularData
BoundaryContactResidue.contactVolume
BoundaryContactResidue.storedStandardContactVolumeData
```

The selected branch provenance exposes:

```text
FPLSelectedCH2BranchProvenance.standardContactResidue
FPLSelectedCH2BranchProvenance.toBoundaryContactSpreadFPLBridge
FPLSelectedCH2BranchProvenance.standardContactResidue_totalVolume_ne_zero
FPLSelectedCH2BranchProvenance.standardContactResidue_coefficient_ne_zero
```

Thus the selected FPL branch supplies the residue and the standard contact
volume package, but the carrier itself remains abstract.

## What Is Not Definitional

The checked Heisenberg calculus supplies the standard compactified boundary
carrier:

```text
ULift HeisenbergBoundaryPoint
```

and the standard formulas:

```text
standardHeisenbergLift_null
standardFiniteHeisenbergLift_pair
standardHeisenbergBoundaryCrossRatio
standardHeisenbergBoundaryTripleProduct
standardFiniteHeisenbergContactVolumeDensity
standardHeisenbergContactVolumeDensityCandidate
```

But the selected FPL residue stores an abstract angular carrier:

```text
provenance.standardContactResidue.angularData.point
```

and an abstract contact-volume carrier:

```text
provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier
```

There is no definitional equality in the current FPL records saying either of
these is the compactified Heisenberg boundary.  Therefore Lean cannot produce
the selected-boundary source merely by unfolding selected provenance.

## Exact Remaining Boundary Data

The missing theorem must provide these fields of:

```text
SelectedHeisenbergContactAngularFormulaInput
```

namely:

```text
chart :
  ULift HeisenbergBoundaryPoint ->
    provenance.standardContactResidue.angularData.point

contactCarrierEquiv :
  provenance.standardContactResidue.angularData.point ≃
    provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier

chart_contactVolumeDensity_eq :
  forall xi,
    provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
      (contactCarrierEquiv (chart xi)) =
        standardHeisenbergContactVolumeDensityCandidate infinityDensity xi
```

For the minimal modular certificate, Stage 5 now has the checked constructor:

```text
SelectedCH2BoundarySourceCertificate.ofChartCarrierDensity
```

It takes the cross-ratio and triple-product angular relations to be equality of
the stored selected angular factor itself.  Thus the modular certificate can be
filled from `chart`, `contactCarrierEquiv`, `infinityDensity`, and
`chart_contactVolumeDensity_eq`.  Stronger sources can still use
`SelectedHeisenbergContactAngularFormulaInput` when they need semantically
refined cross-ratio/triple predicates.

The finite-density part is already normalized by the checked candidate:

```text
standardHeisenbergContactVolumeDensityCandidate (some (zeta,t)) = 4
```

The global compactified source theorem still has to choose and justify the
infinity density convention against the selected FPL compactification carrier.

## Consequence

The boundary source completion is not blocked by missing algebraic Heisenberg
formulas.  Those are checked.  It is blocked by the need to identify the
abstract FPL-selected angular/contact carriers with the standard
one-point-compactified Heisenberg carrier and to prove that the stored angular
factor and stored contact-volume density are the standard CR/contact readouts.
