# Finite Hermitian Involution Roadmap

The complex `CH2` calculus should be written so that a later finite Hermitian
analogue is not blocked.  The key is to avoid making transcendental phase
functions part of the algebraic core.

## Replace Complex Conjugation By An Involution

Abstract carrier:

```text
K : field
bar : K -> K
bar(bar x) = x
bar(x+y) = bar x + bar y
bar(xy) = bar x bar y
```

Hermitian form:

```text
h(lambda z, mu w) = lambda * bar(mu) * h(z,w)
h(w,z) = bar(h(z,w)).
```

Norm scalars:

```text
N(lambda) = lambda * bar(lambda).
```

Over `C`, `N(C^*) = R_{>0}`.  Over a finite quadratic extension
`F_{q^2}/F_q`, `N(F_{q^2}^*) = F_q^*`.

## Pair Invariant

The pair invariant is purely Hermitian:

```text
eta_H([z],[w])
  = h(z,w)h(w,z)/(h(z,z)h(w,w)).
```

It lands in the involution-fixed subfield when the denominator is nonzero.
No metric positivity is needed for the algebraic identity:

```text
eta_H([lambda z],[mu w]) = eta_H([z],[w]).
```

The quadrance form remains:

```text
q_H = 1 - eta_H
    = (h(z,z)h(w,w)-h(z,w)h(w,z))/(h(z,z)h(w,w)).
```

## Triple Product Phase Class

The triple product is:

```text
T_H(z1,z2,z3)
  = -h(z1,z2)h(z2,z3)h(z3,z1).
```

Projective rescaling gives:

```text
T_H(lambda_i z_i)
  = N(lambda_1)N(lambda_2)N(lambda_3) T_H(z_i).
```

Therefore the algebraic phase class is not `arg(T_H)`.  It is the class:

```text
[T_H] in K^* / N(K^*)
```

or, more precisely, in the quotient by products of norm scalars.  For `C`,
this is the usual phase quotient `C^*/R_{>0}`.  For `F_{q^2}`, it is the
finite unit-circle quotient determined by the norm map.

The current checked Lean seeds:

```text
RawHermitianForm.PhaseEquivalent
TripleRepresentative.phaseEquivalent_of_rescaledFrom
ProjectiveHermitianForm.NormPhaseEquivalent
ProjectiveHermitianForm.NormPhaseClass
ProjectiveHermitianForm.projectiveTripleNormPhase
InvolutivePhaseQuotientData
InvolutivePhaseQuotientData.PhaseClass
RawHermitianFormOver
RawHermitianFormOver.gramDet2_smul
RawHermitianFormOver.tripleProduct_smul
RawHermitianFormOver.crossRatioScale_factors_eq
ProjectiveHermitianFormOver
ProjectiveHermitianFormOver.ProjectivePoint
ProjectiveHermitianFormOver.NonNullPairPoint
ProjectiveHermitianFormOver.projectivePairEta
ProjectiveHermitianFormOver.projectiveQuadrance
ProjectiveHermitianFormOver.CrossRatioPoint
ProjectiveHermitianFormOver.projectiveCrossRatio
ProjectiveHermitianFormOver.ScaleStablePredicate
ProjectiveHermitianFormOver.nullPredicate
ProjectiveHermitianFormOver.nullRepresentative_vec_ne_zero
ProjectiveHermitianFormOver.nullRepresentative_diagonal_eq_zero
ProjectiveHermitianFormOver.anisotropicPredicate
ProjectiveHermitianFormOver.NullProjectivePoint
ProjectiveHermitianFormOver.AnisotropicProjectivePoint
ProjectiveHermitianFormOver.ChosenPolarityStrata
ProjectiveHermitianFormOver.ChosenNegativeProjectivePoint
ProjectiveHermitianFormOver.ChosenPositiveProjectivePoint
ProjectiveHermitianFormOver.finiteGF4Scalar
ProjectiveHermitianFormOver.finiteGF4Star
ProjectiveHermitianFormOver.finiteGF4_star_star
ProjectiveHermitianFormOver.finiteGF4_star_add
ProjectiveHermitianFormOver.finiteGF4_star_mul
ProjectiveHermitianFormOver.finiteGF4_card
ProjectiveHermitianFormOver.finiteGF4UnitsFintype
ProjectiveHermitianFormOver.finiteGF4_units_card
ProjectiveHermitianFormOver.finiteGF4HermitianNorm
ProjectiveHermitianFormOver.finiteGF4HermitianNorm_zero
ProjectiveHermitianFormOver.finiteGF4HermitianNorm_eq_one_of_ne_zero
ProjectiveHermitianFormOver.finiteGF4HermitianNorm_eq_zero_iff
ProjectiveHermitianFormOver.finiteGF4HermitianPlane
ProjectiveHermitianFormOver.finiteGF4HermitianForm
ProjectiveHermitianFormOver.finiteGF4HermitianForm_diagonal_eq_zero_of_two_nonzero_01
ProjectiveHermitianFormOver.finiteGF4HermitianForm_diagonal_eq_zero_of_two_nonzero_02
ProjectiveHermitianFormOver.finiteGF4HermitianForm_diagonal_eq_zero_of_two_nonzero_12
ProjectiveHermitianFormOver.finiteGF4HermitianForm_diagonal_eq_one_of_three_nonzero
ProjectiveHermitianFormOver.finiteGF4HermitianForm_diagonal_eq_one_of_only_nonzero_0
ProjectiveHermitianFormOver.finiteGF4HermitianForm_diagonal_eq_one_of_only_nonzero_1
ProjectiveHermitianFormOver.finiteGF4HermitianForm_diagonal_eq_one_of_only_nonzero_2
ProjectiveHermitianFormOver.finiteGF4HermitianPlane_eq_zero_of_coords_eq_zero
ProjectiveHermitianFormOver.finiteGF4HermitianForm_null_support_iff
ProjectiveHermitianFormOver.finiteGF4HermitianForm_anisotropic_support_iff
ProjectiveHermitianFormOver.finiteGF4NullSupport_card
ProjectiveHermitianFormOver.finiteGF4AnisotropicSupport_card
ProjectiveHermitianFormOver.finiteGF4HermitianPlane_card
ProjectiveHermitianFormOver.finiteGF4HermitianPlane_exists_coord_ne_zero_of_ne_zero
ProjectiveHermitianFormOver.finiteGF4HermitianPlane_smul_eq_smul_of_ne_zero
ProjectiveHermitianFormOver.finiteGF4HermitianPlane_smul_eq_self_of_ne_zero
ProjectiveHermitianFormOver.finiteGF4ProjectivePoint
ProjectiveHermitianFormOver.finiteGF4NullProjectivePoint
ProjectiveHermitianFormOver.finiteGF4NullProjectiveRepresentative
ProjectiveHermitianFormOver.finiteGF4NullProjectivePointFintype
ProjectiveHermitianFormOver.finiteGF4NullProjectiveRepresentative_card
ProjectiveHermitianFormOver.finiteGF4NullProjectiveRepresentative_vec_ne_zero
ProjectiveHermitianFormOver.finiteGF4NullProjectiveRepresentative_diagonal_eq_zero
ProjectiveHermitianFormOver.finiteGF4NullProjectiveRepresentative_smul_eq_self
ProjectiveHermitianFormOver.finiteGF4NullProjectiveRepresentative_smul_left_cancel
ProjectiveHermitianFormOver.finiteProjectiveOrbitCount_card
ProjectiveHermitianFormOver.finiteProjectiveOrbitCount_point_card_eq_of_mul
ProjectiveHermitianFormOver.finiteProjectiveOrbitCount_filter_card_eq_of_mul
ProjectiveHermitianFormOver.FiniteProjectiveOrbitCountRoute
ProjectiveHermitianFormOver.FiniteProjectiveOrbitCountRoute.point_card_eq
ProjectiveHermitianFormOver.FiniteProjectiveOrbitCountRoute.representative_card_eq
ProjectiveHermitianFormOver.FiniteProjectiveOrbitCountRoute.filter_card_eq
ProjectiveHermitianFormOver.finiteCard_filter_univ_existsUnique
ProjectiveHermitianFormOver.finiteProjectiveOrbitCount_point_card_eq_nine
ProjectiveHermitianFormOver.finiteProjectiveOrbitCount_point_card_eq_twelve
ProjectiveHermitianFormOver.h_eq_zero_iff_of_projectivelyEquivalent
ProjectiveHermitianFormOver.StableProjectiveOrthogonal
ProjectiveHermitianFormOver.StableProjectiveOrthogonalPoint
ProjectiveHermitianFormOver.BoundaryChainIncidence
ProjectiveHermitianFormOver.boundaryChainIncidence_mk
ProjectiveHermitianFormOver.boundaryChainIncidence_scale_mk
ProjectiveHermitianFormOver.BoundaryPointsOnChain
ProjectiveHermitianFormOver.PositivePolesThroughBoundaryPoint
ProjectiveHermitianFormOver.CommonPositivePolesThroughBoundaryPair
ProjectiveHermitianFormOver.boundaryPointsOnChain_card_eq_filter
ProjectiveHermitianFormOver.positivePolesThroughBoundaryPoint_card_eq_filter
ProjectiveHermitianFormOver.commonPositivePolesThroughBoundaryPair_card_eq_filter
ProjectiveHermitianFormOver.stableProjectiveFiberEquivUnitsOfFree
ProjectiveHermitianFormOver.finiteGF4NullRepresentativeToProjectivePoint
ProjectiveHermitianFormOver.finiteGF4NullProjectivePoint_card_eq_nine_of_rep_count_and_fiber_torsors
ProjectiveHermitianFormOver.finiteGF4NullProjectivePoint_card_eq_nine_of_fiber_torsors
ProjectiveHermitianFormOver.finiteGF4NullProjectiveFiberEquivUnits
ProjectiveHermitianFormOver.finiteGF4NullProjectivePoint_card_eq_nine
ProjectiveHermitianFormOver.finiteGF4NullProjectivePointOrbitCountRoute
ProjectiveHermitianFormOver.finiteGF4NullProjectivePoint_card_eq_nine_viaOrbitCountRoute
ProjectiveHermitianFormOver.finiteGF4AnisotropicProjectivePoint
ProjectiveHermitianFormOver.finiteGF4PolarityStrata
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectiveRepresentative
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectiveRepresentativeFintype
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectiveRepresentative_card
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectiveRepresentative_vec_ne_zero
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectiveRepresentative_smul_left_cancel
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectivePoint
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectivePointFintype
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveRepresentativeToProjectivePoint
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectivePoint_card_eq_twelve_of_rep_count_and_fiber_torsors
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectivePoint_card_eq_twelve_of_fiber_torsors
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectiveFiberEquivUnits
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectivePoint_card_eq_twelve
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectivePointOrbitCountRoute
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectivePoint_card_eq_twelve_viaOrbitCountRoute
ProjectiveHermitianFormOver.finiteProjectiveOrbitCount_point_card_eq_four
ProjectiveHermitianFormOver.finiteGF4NullProjectivePoint_card_eq_orderTwoUnitalPointCount
ProjectiveHermitianFormOver.finiteGF4ChosenPositiveProjectivePoint_card_eq_orderTwoUnitalChainCount
ProjectiveHermitianFormOver.finiteGF4OrderTwoUnitalParameterIdentity
ProjectiveHermitianFormOver.finiteGF4NullSupportPattern
ProjectiveHermitianFormOver.finiteGF4PositiveSupportPattern
ProjectiveHermitianFormOver.finiteGF4_smul_coord_eq_zero_iff
ProjectiveHermitianFormOver.finiteGF4NullVectorSupportPattern_smul
ProjectiveHermitianFormOver.finiteGF4PositiveVectorSupportPattern_smul
ProjectiveHermitianFormOver.finiteGF4NullVectorSupportPattern_eq_support01
ProjectiveHermitianFormOver.finiteGF4NullVectorSupportPattern_eq_support02
ProjectiveHermitianFormOver.finiteGF4NullVectorSupportPattern_eq_support12
ProjectiveHermitianFormOver.finiteGF4PositiveVectorSupportPattern_eq_coordinate0
ProjectiveHermitianFormOver.finiteGF4PositiveVectorSupportPattern_eq_coordinate1
ProjectiveHermitianFormOver.finiteGF4PositiveVectorSupportPattern_eq_coordinate2
ProjectiveHermitianFormOver.finiteGF4PositiveVectorSupportPattern_eq_fullSupport
ProjectiveHermitianFormOver.finiteGF4NullVectorSupportPattern_eq_of_projectivelyEquivalent
ProjectiveHermitianFormOver.finiteGF4PositiveVectorSupportPattern_eq_of_projectivelyEquivalent
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupportPattern
ProjectiveHermitianFormOver.finiteGF4PositiveProjectiveSupportPattern
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupportPattern_mk
ProjectiveHermitianFormOver.finiteGF4PositiveProjectiveSupportPattern_mk
ProjectiveHermitianFormOver.finiteGF4Support01_ratio_eq_of_projectivelyEquivalent
ProjectiveHermitianFormOver.finiteGF4Support02_ratio_eq_of_projectivelyEquivalent
ProjectiveHermitianFormOver.finiteGF4Support12_ratio_eq_of_projectivelyEquivalent
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupport01EquivUnits
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupport02EquivUnits
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupport12EquivUnits
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupportPattern_support01_card
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupportPattern_support02_card
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupportPattern_support12_card
ProjectiveHermitianFormOver.finiteGF4NullProjectiveSupportPattern_cases
ProjectiveHermitianFormOver.finiteGF4NullRepresentativeSupportPattern_out_eq_projective
ProjectiveHermitianFormOver.finiteGF4PositiveRepresentativeSupportPattern_out_eq_projective
ProjectiveHermitianFormOver.finiteGF4NullRepresentativeSupportPattern_support01_coords
ProjectiveHermitianFormOver.finiteGF4NullRepresentativeSupportPattern_support02_coords
ProjectiveHermitianFormOver.finiteGF4NullRepresentativeSupportPattern_support12_coords
ProjectiveHermitianFormOver.finiteGF4PositiveRepresentativeSupportPattern_coordinate0_coords
ProjectiveHermitianFormOver.finiteGF4PositiveRepresentativeSupportPattern_coordinate1_coords
ProjectiveHermitianFormOver.finiteGF4PositiveRepresentativeSupportPattern_coordinate2_coords
ProjectiveHermitianFormOver.finiteGF4PositiveRepresentativeSupportPattern_fullSupport_coords
ProjectiveHermitianFormOver.finiteGF4PositiveProjectiveSupportPattern_cases
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonality_coordinate0_iff_support12
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonality_coordinate1_iff_support02
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonality_coordinate2_iff_support01
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_coordinate0_iff_support12
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_coordinate1_iff_support02
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_coordinate2_iff_support01
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_coordinate0_points_card
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_coordinate1_points_card
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_coordinate2_points_card
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport01Orthogonal_projectivelyEquivalent
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport02Orthogonal_projectivelyEquivalent
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport12Orthogonal_projectivelyEquivalent
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_exists_support01
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_exists_support02
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_exists_support12
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_existsUnique_support01
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_existsUnique_support02
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_existsUnique_support12
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_support01_card
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_support02_card
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_support12_card
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_fullSupport_points_card
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_points_card
ProjectiveHermitianFormOver.finiteGF4Support01OrthogonalFullSupportPoleEquivUnitsProd
ProjectiveHermitianFormOver.finiteGF4Support02OrthogonalFullSupportPoleEquivUnitsProd
ProjectiveHermitianFormOver.finiteGF4Support12OrthogonalFullSupportPoleEquivUnitsProd
ProjectiveHermitianFormOver.finiteGF4Support01OrthogonalFullSupportPole_card
ProjectiveHermitianFormOver.finiteGF4Support02OrthogonalFullSupportPole_card
ProjectiveHermitianFormOver.finiteGF4Support12OrthogonalFullSupportPole_card
ProjectiveHermitianFormOver.finiteGF4PositiveOrthogonalToSupport01_card
ProjectiveHermitianFormOver.finiteGF4PositiveOrthogonalToSupport02_card
ProjectiveHermitianFormOver.finiteGF4PositiveOrthogonalToSupport12_card
ProjectiveHermitianFormOver.finiteGF4PositiveRepresentativesOrthogonalToNull_card
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_chainsThroughPoint_card
ProjectiveHermitianFormOver.finiteAffinePlaneOrderThreePoint
ProjectiveHermitianFormOver.finiteAffinePlaneOrderThreeLine
ProjectiveHermitianFormOver.finiteAffinePlaneOrderThreeIncidence
ProjectiveHermitianFormOver.finiteAffinePlaneOrderThreeLine_points_card
ProjectiveHermitianFormOver.finiteAffinePlaneOrderThreePoint_lines_card
ProjectiveHermitianFormOver.finiteAffinePlaneOrderThree_uniqueLine_through_pair
ProjectiveHermitianFormOver.finiteGF4NullProjectivePointEquivAffinePoint
ProjectiveHermitianFormOver.finiteAffinePlaneOrderThreeLineEquivGF4PositivePoint
ProjectiveHermitianFormOver.finiteGF4TransportedAffineUnitalIncidence
ProjectiveHermitianFormOver.finiteGF4TransportedAffinePositivePoleIncidence
ProjectiveHermitianFormOver.finiteGF4TransportedAffinePositivePoleUnitalModel
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_iff_boundaryChainIncidence
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityIncidence_mk
ProjectiveHermitianFormOver.finiteGF4NullOrthogonalToSupport0EquivSupport12
ProjectiveHermitianFormOver.finiteGF4NullOrthogonalToSupport0_card
ProjectiveHermitianFormOver.finiteGF4NullOrthogonalToSupport1EquivSupport02
ProjectiveHermitianFormOver.finiteGF4NullOrthogonalToSupport1_card
ProjectiveHermitianFormOver.finiteGF4NullOrthogonalToSupport2EquivSupport01
ProjectiveHermitianFormOver.finiteGF4NullOrthogonalToSupport2_card
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport01OrthogonalEquivUnits
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport01Orthogonal_card
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport02OrthogonalEquivUnits
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport02Orthogonal_card
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport12OrthogonalEquivUnits
ProjectiveHermitianFormOver.finiteGF4FullSupportPoleSupport12Orthogonal_card
ProjectiveHermitianFormOver.finiteGF4NullOrthogonalToFullSupport_card
ProjectiveHermitianFormOver.finiteGF4TransportedAffineUnitalModel
ProjectiveHermitianFormOver.finiteGF4TransportedAffineUnitalModel_unital_card_identity
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityPositivePoleUnitalModel
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityPositivePoleUnitalModel_unital_card_identity
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityUnitalModelOfCompatibleLabelling
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityCompatibleLabelling
ProjectiveHermitianFormOver.finiteGF4HermitianOrthogonalityCompatibleLabelling.toUnitalModel
ProjectiveHermitianFormOver.finiteGF4TransportedPositivePoleHermitianCompatible
ProjectiveHermitianFormOver.finiteGF4TransportedPositivePoleHermitianCompatible.toCompatibleLabelling
ProjectiveHermitianFormOver.finiteGF4TransportedPositivePoleHermitianCompatible.toUnitalModel
ProjectiveHermitianFormOver.finiteGF4TransportedPositivePoleHermitianCompatible.toUnitalModel_unital_card_identity
ProjectiveHermitianFormOver.FiniteHermitianUnitalModel
FiniteHermitianUnitalModel.pointsOnChain
FiniteHermitianUnitalModel.chainsThroughPoint
FiniteHermitianUnitalModel.chainsThroughPair
FiniteHermitianUnitalModel.boundary_card_eq
FiniteHermitianUnitalModel.chain_card_eq
FiniteHermitianUnitalModel.chain_has_q_add_one_boundary_points
FiniteHermitianUnitalModel.point_lies_on_q_squared_chains
FiniteHermitianUnitalModel.exists_chain_through_pair
FiniteHermitianUnitalModel.chain_through_pair_unique
FiniteHermitianUnitalModel.pair_lies_on_unique_chain_card
FiniteHermitianUnitalModel.incidence_count_by_chains
FiniteHermitianUnitalModel.incidence_count_by_boundary
FiniteHermitianUnitalModel.unital_parameter_incidence_identity
FiniteHermitianUnitalModel.unital_card_incidence_identity
```

show the complex norm-scalar quotient after the scalar-action group laws are
added, together with a checked abstract phase-quotient interface and a checked
starred-scalar Hermitian scaling/projective-pair interface that future complex
and finite-field models can instantiate.  The same layer now also supplies
scale-stable null and anisotropic projective strata, plus a model-chosen
algebraic polarity split for negative/positive replacements when no order is
available.

The smallest quadratic finite-field scalar model is now checked: `F_4/F_2` is
represented by `GaloisField 2 2`, the involution is Frobenius `x -> x^2`, and
the standard diagonal Hermitian form on `F_4^3` instantiates the projective
Hermitian interface.  The nonzero scalar group has checked cardinality `3`,
and the Hermitian scalar norm has been classified: it is `0` exactly at zero
and `1` on every nonzero scalar.  Thus the standard diagonal form on `F_4^3`
has checked support-size consequences: each two-nonzero-coordinate pattern is
isotropic, while one or three nonzero coordinates give diagonal value `1`.
This is now packaged as two exact support classifications: nonzero isotropic
vectors are exactly the three two-coordinate support patterns, and anisotropic
vectors are exactly the odd-support patterns.  Counting those support patterns
is now checked: there are `27` nonzero isotropic representatives and `36`
chosen-positive anisotropic representatives.
The null projective stratum now uses nonzero isotropic representatives,
excluding the zero vector before quotienting, and scalar rescaling acts freely
on those representatives and on chosen-positive anisotropic representatives.
The concrete `F_4` null-boundary and chosen-positive-pole quotient types also
have finite instances.  This verifies that the abstract starred-scalar layer
has a genuine finite Hermitian scalar/projective model with concrete
representative counts, concrete quotient-fiber torsors, and exact quotient
cardinalities.  The quotient counts are also checked in the standard
order-two unital parameter forms `2^3+1` and `2^2(2^2-2+1)`, and the parameter
double-count identity is checked at `q=2`.  A concrete order-two unital model
is also checked by transporting the affine plane of order three across the
checked `9`-point null quotient and `12`-point chosen-positive quotient.
The transported incidence is available both with affine lines as chains and
directly with chosen-positive poles as chains.
The intrinsic Hermitian orthogonality incidence relation between those two
quotients is now also defined, and its descent from representatives is checked
by projective rescaling invariance of the Hermitian zero equation.
At the concrete representative level, the coordinate-pole and full-support
normal forms are now checked.  A positive representative supported only in
coordinate `0`, `1`, or `2` is orthogonal exactly to the opposite
two-coordinate null support class, and each such raw fiber has `9` null
representatives before quotienting.  A full-support positive representative
meets each of the three two-coordinate null support classes in a three-element
scalar torsor, again giving `9` raw orthogonal null representatives in total.
The support language has also been lifted through the projective quotient:
null projective points have three quotient-safe two-coordinate support labels,
positive poles have coordinate/full-support labels, and both labels agree with
representative labels after quotienting.  Each null support label has a
quotient ratio chart equivalent to the nonzero scalar group, so the three
support classes each have cardinality `3` and exhaust the null boundary.
For coordinate positive poles this already gives quotient-level incidence
normal forms: coordinate `0`, `1`, and `2` poles are Hermitian-orthogonal
exactly to null projective points with support labels `12`, `02`, and `01`,
respectively; each such coordinate-pole chain has exactly `3` null projective
points.
For full-support positive poles, the quotient-level support slices are now
exact: each such pole is Hermitian-orthogonal to exactly one null projective
point in each of the three two-coordinate support labels, and each
support-filtered incidence set has cardinality `1`; hence the whole
full-support positive-pole chain has exactly `3` null projective points.
Since the coordinate and full-support cases exhaust the chosen-positive
quotient, every chosen-positive projective pole now has exactly `3` null
projective points on its intrinsic Hermitian orthogonality chain.  The dual
row count is also checked directly: every null projective point has `12` raw
orthogonal chosen-positive representatives, and quotienting by the
three-element nonzero scalar fibers gives exactly `4` chosen-positive
projective poles.  The direct unique-chain law is now checked too: two
distinct null projective points lie on exactly one intrinsic Hermitian
positive-pole chain.  Same-support pairs force the omitted coordinate pole,
while mixed-support pairs force a full-support pole that is unique up to
projective scale.  These intrinsic row, chain, and unique-chain facts now
assemble the direct positive-pole Hermitian unital model:

```text
finiteGF4HermitianOrthogonalityPositivePoleUnitalModel
finiteGF4HermitianOrthogonalityPositivePoleUnitalModel_boundary_card
finiteGF4HermitianOrthogonalityPositivePoleUnitalModel_chain_card
finiteGF4HermitianOrthogonalityPositivePoleUnitalModel_unital_card_identity
```

The transported positive-pole incidence remains a comparison target for one
noncanonical labelling, but it should not be used as the definition of the
Hermitian incidence calculus.  Any affine-line-to-positive-pole labelling
compatible with the intrinsic relation constructs an affine-line-labelled
comparison model.  The compatible labelling itself is packaged as a named Lean
certificate target:

```text
finiteGF4HermitianOrthogonalityCompatibleLabelling
finiteGF4HermitianOrthogonalityCompatibleLabelling.toUnitalModel
finiteGF4HermitianOrthogonalityCompatibleLabelling.toUnitalModel_boundary_card
finiteGF4HermitianOrthogonalityCompatibleLabelling.toUnitalModel_chain_card
finiteGF4HermitianOrthogonalityCompatibleLabelling.toUnitalModel_unital_card_identity
```

There is also a sharper fixed-chart target:

```text
finiteGF4TransportedPositivePoleHermitianCompatible
finiteGF4TransportedPositivePoleHermitianCompatible.toCompatibleLabelling
finiteGF4TransportedPositivePoleHermitianCompatible.toUnitalModel
finiteGF4TransportedPositivePoleHermitianCompatible.toUnitalModel_unital_card_identity
```

The certificate is an internal finite-CH2 normal-form goal.  It should be
proved from the explicit `F_4/F_2` Hermitian coordinates and the transported
positive-pole labelling, not from any external branch or source-packet data.
Once supplied, it gives the affine-line-labelled comparison model and a check
that the noncanonical transported incidence agrees with the already-defined
direct positive-pole Hermitian model.

The quotient-cardinality route is now formalized abstractly.  If a finite
representative-to-projective-point map has every fiber equivalent to the
nonzero scalar fiber, then the representative count is the projective-point
count times the scalar count.  The concrete order-two fibers are now checked
nonzero-scalar torsors, giving:

```text
27 representatives and 3 nonzero scalars -> 9 projective null-boundary points.
36 representatives and 3 nonzero scalars -> 12 projective positive poles.
```

Thus the concrete `F_4` quotient-count step is closed, the order-two finite
unital scaffold has a transported incidence model, and the representative
orthogonality normal forms, support-ratio charts, coordinate-pole quotient
chain counts, full-support quotient chain counts, the all-positive-pole
Hermitian chain count, the intrinsic null-row count, and the intrinsic
unique-chain law for distinct null pairs are checked.  The next finite task is
to promote the checked general support-count spine into actual norm-fiber
normal forms over `F_{q^2}`.

## General `F_{q^2}` Normal-Form Target

The order-two proof should generalize by replacing support counting over
`F_4^*` with norm-fiber and projective-ratio counting over the quadratic
extension `F_{q^2}/F_q`.

Use the standard diagonal Hermitian form on `F_{q^2}^3`,

```text
h(z,p) = z_0 conjugate(p_0)
       + z_1 conjugate(p_1)
       + z_2 conjugate(p_2).
```

The finite-field facts needed by the coordinate normal forms are:

```text
|F_{q^2}^*| = q^2 - 1
|F_q^*|     = q - 1
|ker N|     = q + 1
N(F_{q^2}^*) = F_q^*
```

where `N(x)=x conjugate(x)`.  For the signed diagonal Hermitian form, a vector
with one nonzero coordinate is anisotropic.  A two-coordinate null vector is
determined by a norm equation.  For instance, support `01` requires

```text
N(z_0) + N(z_1) = 0.
```

Over `F_4/F_2` this condition is automatic for two nonzero coordinates
because every nonzero norm is `1` and the characteristic is two.  For general
`q`, the first extra normal-form step is to solve the relevant norm equation
and then quotient by projective scalar rescaling.  Unlike the order-two model,
the general null boundary also has a full-support stratum.  Its norm values
are triples `(a,b,c)` in `F_q^*` satisfying the signed diagonal equation,
for example `a + b = c`, so there are `(q-1)(q-2)` norm-value triples and
`(q-2)(q+1)^2` full-support projective null points.

The checked arithmetic support-count spine is:

```text
three two-coordinate null strata  3(q+1)
full-support null stratum         (q-2)(q+1)^2
total                             q^3+1
```

In order two the full-support term vanishes, explaining why the checked
`F_4/F_2` null support classification has only the three two-coordinate
classes.

The matching anisotropic positive-pole support-count spine is also checked.
The coordinate-support strata contribute `3`; the two-coordinate anisotropic
strata contribute `3(q-2)(q+1)`; and the full-support anisotropic stratum
contributes

```text
(q+1)^2((q-1)^2 - (q-2)).
```

Together these add to the expected positive-pole count
`q^2(q^2 - q + 1)`.  In order two the two-coordinate anisotropic term
vanishes, leaving the coordinate and full-support support classes used by the
checked `F_4/F_2` model.

The Lean layer now also records the norm-value, norm-fiber, and
representative-to-projective quotient arithmetic expected from the norm map.
The projective scalar fiber has size `(q-1)(q+1)`.  For example:

```text
two-coordinate null representatives
  = (q-1)(q+1)^2
  = (q-1)(q+1) * (q+1),

full-support null representatives
  = (q-1)(q-2)(q+1)^3
  = (q-1)(q+1) * (q-2)(q+1)^2.
```

Analogous quotient identities are checked for coordinate, two-coordinate, and
full-support anisotropic representatives.  The remaining mathematical input is
therefore sharper: instantiate these arithmetic profiles with actual
finite-field norm-map fibers; the base signed diagonal equation counts are
now supplied generically by finite additive-group counting below.

Lean records the arithmetic form of this remaining input as:

```text
FiniteHermitianNormMapSupportWitness
```

This witness asks for finite types for the norm fiber, projective scalar
fiber, and the signed-diagonal norm-value solution sets.  Once supplied, its
projection theorems recover the representative totals and projective quotient
identities automatically.  It also exposes the total support-count readouts
needed by the finite positive-pole package:

```text
FiniteHermitianNormMapSupportWitness.nullBoundarySupportTotal_from_witness
FiniteHermitianNormMapSupportWitness.anisotropicSupportTotal_from_witness
```

There is now also a more semantic source target:

```text
FiniteHermitianNormMapEquationWitness
```

This version does not allow the finite types to be arbitrary placeholders.  It
asks for a scalar carrier, a norm-value carrier, a norm map, the unit norm
fiber, the nonzero projective-scalar fiber, and signed-diagonal norm-value
equation predicates.  Its fields are finite subtypes of those actual norm-map
and equation predicates.  The checked projection
`FiniteHermitianNormMapEquationWitness.toSupportWitness` turns such semantic
data into the arithmetic `FiniteHermitianNormMapSupportWitness`.  It also now
exposes direct representative-total and projective-quotient readouts:

```text
FiniteHermitianNormMapEquationWitness.twoCoordinateNullRepresentativeTotal_from_equationWitness
FiniteHermitianNormMapEquationWitness.fullSupportNullRepresentativeTotal_from_equationWitness
FiniteHermitianNormMapEquationWitness.coordinateAnisotropicRepresentativeTotal_from_equationWitness
FiniteHermitianNormMapEquationWitness.twoCoordinateAnisotropicRepresentativeTotal_from_equationWitness
FiniteHermitianNormMapEquationWitness.fullSupportAnisotropicRepresentativeTotal_from_equationWitness
FiniteHermitianNormMapEquationWitness.projectiveScalarFiber_mul_twoCoordinateNullSupport_from_equationWitness
FiniteHermitianNormMapEquationWitness.projectiveScalarFiber_mul_fullSupportNullSupport_from_equationWitness
FiniteHermitianNormMapEquationWitness.projectiveScalarFiber_mul_coordinateAnisotropicSupport_from_equationWitness
FiniteHermitianNormMapEquationWitness.projectiveScalarFiber_mul_twoCoordinateAnisotropicSupport_from_equationWitness
FiniteHermitianNormMapEquationWitness.projectiveScalarFiber_mul_fullSupportAnisotropicSupport_from_equationWitness
```

The total-count readouts

```text
FiniteHermitianNormMapEquationWitness.nullBoundarySupportTotal_from_equationWitness
FiniteHermitianNormMapEquationWitness.anisotropicSupportTotal_from_equationWitness
FiniteHermitianNormMapEquationWitness.supportTotalIncidenceIdentity_from_equationWitness
```

recover the same null-boundary total, anisotropic positive-pole total, and
support-level incidence double count.  Thus the remaining general finite-field
step is now exactly to instantiate this semantic witness from the norm map of
`F_{q^2}/F_q` beyond the checked order-two case.

There is now a sharper signed-diagonal source target:

```text
FiniteHermitianSignedNormEquationWitness
```

This version supplies zero, addition, and negation on the norm-value carrier,
then defines the five support predicates by the actual signed diagonal
equations.  The two-coordinate null slot chooses a nonzero norm value `a`
with nonzero `-a`; the full-support null slot chooses nonzero `a,b` with
nonzero `a+b`; the coordinate anisotropic slot is a nonzero norm value; the
two-coordinate anisotropic slot excludes `a+b=0`; and the full-support
anisotropic slot excludes `a+b-c=0`.  Its projection
`FiniteHermitianSignedNormEquationWitness.toEquationWitness` fills the
semantic witness above, and the checked readouts
`FiniteHermitianSignedNormEquationWitness.nullBoundarySupportTotal_from_signedEquationWitness`,
`FiniteHermitianSignedNormEquationWitness.anisotropicSupportTotal_from_signedEquationWitness`,
and
`FiniteHermitianSignedNormEquationWitness.supportTotalIncidenceIdentity_from_signedEquationWitness`
recover the same total counts and support double count.  Thus the general
`F_{q^2}/F_q` task has a more precise target: instantiate this signed equation
package from the base-field norm values and the norm-surjectivity fibers.

The signed target is now factored into the two pieces that the finite-field
proof should naturally supply:

```text
FiniteHermitianNormFiberWitness
FiniteHermitianBaseNormValueEquationWitness
```

The first packet records only the scalar-side norm-one fiber and the nonzero
projective scalar fiber.  The second packet records only the five base
norm-value signed equation subtypes and their cardinalities.  The checked
assembler

```text
finiteHermitianSignedNormEquationWitnessOfBaseAndFibers
```

combines those two packets into a full
`FiniteHermitianSignedNormEquationWitness`, and the projections
`FiniteHermitianSignedNormEquationWitness.toNormFiberWitness` and
`FiniteHermitianSignedNormEquationWitness.toBaseNormValueEquationWitness`
recover the two components from any completed signed witness.  The assembler
has named null-boundary, anisotropic positive-pole, and support double-count
readouts, so downstream proofs do not have to unpack the monolithic signed
record.  This makes the
general `F_{q^2}/F_q` proof route explicit: the finite-field norm theorem
supplies the fiber packet, while finite base-field additive counting supplies
the signed equation packet.

The base equation packet is now checked generically from finite additive-group
counting.  For any finite additive group, Lean proves:

```text
finiteBaseNonzeroSubtype_card
finiteBaseTwoExclusionsSubtype_card
finiteAdditiveBaseSignedPair_card
finiteAdditiveBaseNonzeroPair_card
finiteAdditiveBaseFullSupportBadFiberEquiv
finiteAdditiveBaseFullSupportBadFiber_card
finiteAdditiveBaseFullSupportAnisotropicFiber_card
finiteAdditiveBaseFullSupportAnisotropicEquivSigma
finiteAdditiveBaseFullSupportAnisotropic_card
finiteAdditiveBaseTwoCoordinateNull_card
finiteAdditiveBaseCoordinateAnisotropic_card
finiteAdditiveBaseFullSupportNull_card
finiteAdditiveBaseTwoCoordinateAnisotropic_card
finiteAdditiveBaseNormValueEquationWitness
```

Thus the nonzero one-coordinate slots have count `q-1`, each fixed nonzero
first coordinate leaves `q-2` admissible second coordinates after excluding
`0` and `-a`, and the signed nonzero-pair/nonzero-sum equation has count
`(q-1)(q-2)`.  The full-support anisotropic complement is also counted:
for each nonzero first coordinate there are `(q-1)^2` nonzero `(b,c)` pairs,
the null slice `a+b-c=0` has `q-2` points, and the complement has
`(q-1)^2-(q-2)` points.  Summing over the `q-1` choices of `a` gives
`(q-1)((q-1)^2-(q-2))`.  These results close all five base signed equation
slots and assemble into `FiniteHermitianBaseNormValueEquationWitness`.
The scalar side is now also wrapped for actual finite-field norm maps.

The scalar-side task is now narrower.  Lean proves:

```text
finiteHermitianProjectiveScalarFiberTotal_eq_sq_sub_one
finiteScalarNonzeroSubtype_card_of_card_sq
finiteHermitianScalarCard_eq_sq_of_finrank_two
finiteSurjectiveNormHom_kernel_card
finiteHermitianFieldNormOneSubtypeEquivUnitsMapNormKer
finiteHermitianFieldNormFiberEquivOfNormEq
finiteHermitianFieldNormFiberEquivUnitOfNonzero
finiteHermitianFieldNormFiber_card_of_nonzero
finiteHermitianNormFiberWitnessOfScalarCardAndUnitFiber
finiteHermitianNormFiberWitnessOfUnitNormHom
finiteHermitianNormFiberWitnessOfFiniteFieldNorm
finiteHermitianSignedNormEquationWitnessOfAdditiveBaseAndScalarUnitFiber
finiteHermitianSignedNormEquationWitnessOfFiniteFieldNorm
finiteHermitianSignedNormEquationWitnessOfFiniteFieldNormRankTwo
FiniteHermitianUnitalSupportProfile
FiniteHermitianSignedNormEquationWitness.toUnitalSupportProfile
finiteHermitianUnitalSupportProfileOfFiniteFieldNorm
finiteHermitianUnitalSupportProfileOfFiniteFieldNormRankTwo
finiteHermitianUnitalSupportProfileOfFiniteFieldNormRankTwo_boundary
finiteHermitianUnitalSupportProfileOfFiniteFieldNormRankTwo_positive
finiteHermitianUnitalSupportProfileOfFiniteFieldNormRankTwo_double_count
FiniteHermitianPositivePoleUnitalRealization
FiniteHermitianPositivePoleUnitalRealization.toPositivePoleUnitalPackage
FiniteHermitianPositivePoleUnitalPackage.toSupportProfileRealization
RankTwoFiniteFieldPositivePoleUnitalRealizationTarget
RankTwoFiniteFieldPositivePoleUnitalCertificate
RankTwoFiniteFieldScalarPlaneSupportProfile
RankTwoFiniteFieldScalarPlaneSupportProfile_boundary
RankTwoFiniteFieldScalarPlaneSupportProfile_positive
RankTwoFiniteFieldScalarPlaneSupportProfile_double_count
RankTwoFiniteFieldScalarPlanePositivePoleUnitalCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate.orthogonalBoundaryPointsOnPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate.orthogonalPositivePolesThroughPoint
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate.orthogonalCommonPolesThroughPair
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate.orthogonalBoundaryPointsOnPole_card
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate.orthogonalPositivePolesThroughPoint_card
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate.orthogonalCommonPolesThroughPair_card
FiniteProjectiveFilteredOrbitCountCertificate
FiniteProjectiveFilteredOrbitCountCertificate.filter_card_eq
FiniteProjectiveFilteredOrbitCountCertificate.representative_card_eq
FiniteProjectiveFilteredOrbitCountCertificate.ofFilterCard
finiteIncidence_column_card_of_pairFiberEquiv
finiteIncidence_column_card_of_puncturedRows_uniquePair
finiteIncidence_puncturedRow_card_of_row_card
finiteIncidence_column_card_of_rows_uniquePair
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityOrbitCountVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityOrbitCountVectorRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityOrbitCountVectorRoute.ofVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityOrbitCountVectorRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityOrbitCountVectorRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityOrbitCountVectorRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityOrbitCountVectorRoute.toPositivePoleUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowOrbitPairCountVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowOrbitPairCountVectorRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowOrbitPairCountVectorRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowOrbitPairCountVectorRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowOrbitPairCountVectorRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowOrbitPairCountVectorRoute.toPositivePoleUnitalPackage_card_identity
HermitianOrthogonalRowNormalFormCertificate
HermitianOrthogonalRowNormalFormCertificate.toFilteredOrbitCountCertificate
HermitianOrthogonalRowNormalFormCertificate.row_card_eq
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormalFormVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormalFormVectorRoute.toRowOrbitPairCountVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormalFormVectorRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormalFormVectorRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormalFormVectorRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormalFormVectorRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormalFormVectorRoute.toPositivePoleUnitalPackage_card_identity
HermitianOrthogonalRowProjectiveChartCertificate
HermitianOrthogonalRowProjectiveChartCertificate.row_card_eq
HermitianOrthogonalRowProjectiveChartCertificate.ofFilterCard
HermitianOrthogonalRowProjectiveChartCertificate.toRowNormalFormCertificate
HermitianOrthogonalRowNormFiberChartCertificate
HermitianOrthogonalRowNormFiberChartCertificate.toProjectiveChartCertificate
HermitianOrthogonalRowNormFiberChartCertificate.row_card_eq
HermitianOrthogonalRowNormFiberChartCertificate.ofFiniteFieldNonzeroNormFiber
HermitianOrthogonalRowFiniteFieldNormFiberChartData
HermitianOrthogonalRowFiniteFieldNormFiberChartData.toNormFiberChartCertificate
HermitianOrthogonalRowFiniteFieldNormFiberParametrizationData
HermitianOrthogonalRowFiniteFieldNormFiberParametrizationData.rowEquiv
HermitianOrthogonalRowFiniteFieldNormFiberParametrizationData.toChartData
hermitianOrthogonalRowPointOfNullVector
HermitianOrthogonalRowFiniteFieldNormFiberRawParametrizationData
HermitianOrthogonalRowFiniteFieldNormFiberRawParametrizationData.toParametrizationData
HermitianOrthogonalRowFiniteFieldNormFiberRawParametrizationData.toChartData
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute.ofVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute.toRowNormalFormVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute.toPositivePoleUnitalPackage_card_identity
finiteGF4HermitianOrthogonalityScalarPlaneProjectiveChartVectorRoute
finiteGF4HermitianOrthogonalityScalarPlaneProjectiveChartVectorRoute_q
finiteGF4HermitianOrthogonalityScalarPlaneProjectiveChartVectorRoute_card_identity
finiteGF4NullSupportPattern_card
finiteGF4HermitianOrthogonalityCoordinate0RowEquivUnits
finiteGF4HermitianOrthogonalityCoordinate1RowEquivUnits
finiteGF4HermitianOrthogonalityCoordinate2RowEquivUnits
finiteGF4HermitianOrthogonalityCoordinate0RowProjectiveChartCertificate
finiteGF4HermitianOrthogonalityCoordinate1RowProjectiveChartCertificate
finiteGF4HermitianOrthogonalityCoordinate2RowProjectiveChartCertificate
finiteGF4HermitianOrthogonalityFullSupportRowPoint
finiteGF4HermitianOrthogonalityFullSupportRowEquivSupportPattern
finiteGF4HermitianOrthogonalityFullSupportRowProjectiveChartCertificate
finiteGF4HermitianOrthogonalityScalarPlaneSupportChartVectorRoute
finiteGF4HermitianOrthogonalityScalarPlaneSupportChartVectorRoute_q
finiteGF4HermitianOrthogonalityScalarPlaneSupportChartVectorRoute_card_identity
OrthogonalUniquePoleLineCertificate
OrthogonalUniquePoleLineCertificate.toVectorRoute
OrthogonalUniquePoleLineCertificate.uniquePole_through_pair
OrthogonalUniquePoleRawLineCertificate
OrthogonalUniquePoleRawLineCertificate.toLineCertificate
OrthogonalUniquePoleRawLineCertificate.toVectorRoute
OrthogonalUniquePoleRawLineCertificate.uniquePole_through_pair
OrthogonalUniquePoleRawScalarMultipleCertificate
OrthogonalUniquePoleRawScalarMultipleCertificate.toRawLineCertificate
OrthogonalUniquePoleRawScalarMultipleCertificate.toLineCertificate
OrthogonalUniquePoleRawScalarMultipleCertificate.toVectorRoute
OrthogonalUniquePoleRawScalarMultipleCertificate.uniquePole_through_pair
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.toRowProjectiveChartVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.toPositivePoleUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.ofFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.toRowProjectiveChartLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.toPositivePoleUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.ofFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.toRowNormFiberChartLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.toPositivePoleUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofParametrizationDataFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofRawParametrizationDataFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofDiagonalParametrizationDataFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofDiagonalQuotientParametrizationDataFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toRowNormFiberEquivLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toRowNormFiberChartLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute.toPositivePoleUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute.toRealization
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute.toScalarPlaneCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute.orthogonalBoundaryPointsOnPole_card
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute.orthogonalPositivePolesThroughPoint_card
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute.uniquePole_through_pair
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute.orthogonalCommonPolesThroughPair_card
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute.toRowNormFiberEquivRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute.toPositivePoleUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute.toRowNormFiberParamRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute.toPositivePoleUnitalPackage_card_identity
diagonalNormFiberRowVec
HermitianOrthogonalRowDiagonalFrame
HermitianOrthogonalRowDiagonalFormulaCertificate
HermitianOrthogonalRowDiagonalFormulaCertificate.rowVec
HermitianOrthogonalRowDiagonalFormulaCertificate.rowVec_null
HermitianOrthogonalRowDiagonalFormulaCertificate.toRowPoint
HermitianOrthogonalRowFiniteFieldNormFiberDiagonalParametrizationData
HermitianOrthogonalRowFiniteFieldNormFiberDiagonalParametrizationData.toRawParametrizationData
HermitianOrthogonalRowFiniteFieldNormFiberDiagonalParametrizationData.toChartData
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute.toRowRawParamRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute.toPositivePoleUnitalPackage_card_identity
OrthogonalUniquePolePairFormulaCertificate
OrthogonalUniquePolePairFormulaCertificate.toRawLineCertificate
OrthogonalUniquePolePairFormulaCertificate.toLineCertificate
OrthogonalUniquePolePairFormulaCertificate.toVectorRoute
OrthogonalUniquePolePairFormulaCertificate.uniquePole_through_pair
OrthogonalUniquePolePairFormulaScalarMultipleCertificate
OrthogonalUniquePolePairFormulaScalarMultipleCertificate.toRawScalarMultipleCertificate
OrthogonalUniquePolePairFormulaScalarMultipleCertificate.toPairFormulaCertificate
OrthogonalUniquePolePairFormulaScalarMultipleCertificate.toRawLineCertificate
OrthogonalUniquePolePairFormulaScalarMultipleCertificate.toLineCertificate
OrthogonalUniquePolePairFormulaScalarMultipleCertificate.toVectorRoute
OrthogonalUniquePolePairFormulaScalarMultipleCertificate.uniquePole_through_pair
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toRowDiagonalRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toRowRawParamRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute.toPositivePoleUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toRowDiagonalPairFormulaRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toRowDiagonalRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toRowRawParamRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toVectorRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toCertificate
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toBoundaryChainUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toBoundaryChainUnitalPackage_card_identity
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toPositivePoleUnitalPackage
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toPositivePoleUnitalPackage_q
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.toPositivePoleUnitalPackage_card_identity
fin3Dot
fin3Cross
fin3Cross_zero
fin3Cross_one
fin3Cross_two
fin3Dot_left_cross
fin3Dot_right_cross
fin3_exists_coord_ne_zero_of_ne_zero
fin3Cross_eq_zero_smul_of_left_coord_zero
fin3Cross_eq_zero_smul_of_left_coord_one
fin3Cross_eq_zero_smul_of_left_coord_two
fin3Cross_eq_zero_projectivelyEquivalent
fin3Cross_ne_zero_of_not_projectivelyEquivalent
fin3HermitianDot
fin3HermitianCrossPole
fin3HermitianCrossPole_zero
fin3HermitianCrossPole_one
fin3HermitianCrossPole_two
fin3HermitianDot_left_crossPole
fin3HermitianDot_right_crossPole
fin3HermitianCrossPole_ne_zero_of_cross_ne_zero
fin3HermitianCrossPole_ne_zero_of_not_projectivelyEquivalent
finiteGF4HermitianForm_h_eq_fin3HermitianDot
finiteGF4HermitianCrossPole_left_orthogonal
finiteGF4HermitianCrossPole_right_orthogonal
finiteGF4HermitianCrossPole_ne_zero_of_not_projectivelyEquivalent
finiteGF4HermitianCrossPole_anisotropic_of_support01_support01
finiteGF4HermitianCrossPole_anisotropic_of_support02_support02
finiteGF4HermitianCrossPole_anisotropic_of_support12_support12
finiteGF4_neg_eq_self
finiteGF4HermitianCrossPole_anisotropic_of_support01_support02
finiteGF4HermitianCrossPole_anisotropic_of_support01_support12
finiteGF4HermitianCrossPole_anisotropic_of_support02_support12
finiteGF4_fin3Cross_comm
finiteGF4_fin3HermitianCrossPole_comm
finiteGF4HermitianCrossPole_anisotropic_of_support02_support01
finiteGF4HermitianCrossPole_anisotropic_of_support12_support01
finiteGF4HermitianCrossPole_anisotropic_of_support12_support02
finiteGF4HermitianCrossPole_anisotropic_of_null_not_equivalent
finiteGF4HermitianCrossPolePositiveRepresentative
finiteGF4HermitianCrossPole_common_positive_scalarMultiple
finiteGF4HermitianCrossPolePairFormulaScalarMultipleCertificate
finiteGF4HermitianOrthogonalityScalarPlaneCertificate
finiteGF4HermitianOrthogonalityScalarPlaneOrbitCountVectorRoute
finiteGF4HermitianOrthogonalityScalarPlaneOrbitCountVectorRoute_q
finiteGF4HermitianOrthogonalityScalarPlaneOrbitCountVectorRoute_card_identity
finiteGF4HermitianOrthogonalityPositivePoleUnitalRealization
```

Thus, once the scalar carrier has cardinality `q^2`, the nonzero scalar
subtype automatically has the projective scalar-fiber count `(q-1)(q+1)`.
The fiber theorem itself is first isolated as an exact-sequence count:
`finiteSurjectiveNormHom_kernel_card` shows that a surjective unit norm
homomorphism
`UnitScalar ->* BaseUnit` with cardinalities `(q-1)(q+1)` and `q-1` has
kernel size `q+1`.  The finite-field wrapper then supplies these classical
facts from mathlib: `FiniteField.unitsMap_norm_surjective` gives surjectivity,
`Fintype.card_units` gives the two unit-group orders, and
`finiteHermitianFieldNormOneSubtypeEquivUnitsMapNormKer` identifies the scalar
norm-one subtype with the kernel.  Consequently a finite field extension
`Scalar/Base` with `|Scalar| = |Base|^2` already produces
`finiteHermitianSignedNormEquationWitnessOfFiniteFieldNorm`; the rank-two
version replaces that cardinality input by `Module.finrank Base Scalar = 2`.
The same norm route now also handles the nonzero fibers used by the row-chart
proof.  If `rhs != 0`, finite-field norm surjectivity chooses a scalar of norm
`rhs`; multiplication by that scalar gives an equivalence between the unit
norm fiber and `{r : Scalar // Algebra.norm Base r = rhs}`.  Therefore every
nonzero norm fiber has cardinality `q+1` in the rank-two finite-field setting.
The signed witness also projects to `FiniteHermitianUnitalSupportProfile`,
which packages exactly the arithmetic target for the finite incidence model:
null-boundary support total `q^3+1`, positive-pole support total
`q^2(q^2-q+1)`, and the support-level unital double count.  This keeps the
remaining general finite-field task honest: what is still missing is the
quotient-level incidence construction realizing that profile, not the scalar
norm arithmetic.

The manuscript now spells out the classical coordinate route for that missing
incidence construction.  For a nonisotropic pole `p`, the orthogonal plane
`p^\perp` is a nondegenerate Hermitian plane.  After choosing an orthogonal
basis with diagonal values `alpha, beta : Base^*`, the null row is charted by

```text
{ r : Scalar^* // Algebra.norm Base r = - beta / alpha }
  -> { null projective x // h(x,p) = 0 }
r |-> [r e1 + e2].
```

The finite-field norm-fiber theorem gives this chart cardinality `q+1`.
Lean now makes this automatic: after one supplies `rhs != 0`, a chart
equivalence with the norm fiber, and a chart equivalence with the Hermitian
row, `HermitianOrthogonalRowNormFiberChartCertificate.ofFiniteFieldNonzeroNormFiber`
fills the norm-fiber certificate and imports the `q+1` count from the checked
nonzero norm-fiber theorem.
The rank-two route now exposes this same reduction at the route level:
for each pole, it is enough to provide `rhs`, `rhs != 0`, a chart equivalent to
the norm fiber, and the equivalence from that chart to the Hermitian row.
For two distinct null projective points `[x]` and `[y]`, Witt index one gives
`h(x,y) != 0`; hence the span has nonsingular Gram matrix
`[[0, h(x,y)], [star h(x,y), 0]]`, and the common orthogonal complement is a
one-dimensional nondegenerate scalar line.  This is exactly the future Lean
content of the row-chart and scalar-line certificates:

As a checked compatibility layer, `HermitianOrthogonalRowProjectiveChartCertificate.ofFilterCard`
also turns an already-proved quotient row count into the tautological row chart,
and `RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartVectorRoute.ofVectorRoute`
uses it to lift any checked vector route through the row-chart interface.  The
concrete order-two model is recorded as
`finiteGF4HermitianOrthogonalityScalarPlaneProjectiveChartVectorRoute`.  This
is deliberately weaker than a diagonal norm-fiber chart, but it keeps the row
interface exercised by the intrinsic Hermitian incidence model.
For the coordinate positive-pole classes the row chart is now genuinely
coordinate-level: `finiteGF4HermitianOrthogonalityCoordinate0RowProjectiveChartCertificate`,
`finiteGF4HermitianOrthogonalityCoordinate1RowProjectiveChartCertificate`, and
`finiteGF4HermitianOrthogonalityCoordinate2RowProjectiveChartCertificate`
identify the opposite null support slice with the unit group
`finiteGF4Scalarˣ`, giving a concrete three-point ratio chart.  The full-support
positive-pole chart is also checked:
`finiteGF4HermitianOrthogonalityFullSupportRowProjectiveChartCertificate` uses
the unique incident null point in each null support slice, with chart
`finiteGF4NullSupportPattern`.  These support-coordinate charts fill
`finiteGF4HermitianOrthogonalityScalarPlaneSupportChartVectorRoute`, so the
checked order-two row-projective-chart route no longer needs the tautological
row chart.  The general diagonal norm-fiber chart remains the next row-side
target.
At the generic level, the coordinate-axis row equations are now also
named.  `fin3Coordinate0RowDiagonalQuotientFormulaCertificate`,
`fin3Coordinate1RowDiagonalQuotientFormulaCertificate`, and
`fin3Coordinate2RowDiagonalQuotientFormulaCertificate` prove that, when a
positive pole is represented on one coordinate axis, the opposite coordinate
row plane has form `e_i + r e_j`, is orthogonal to the pole, and is null
precisely through the norm-fiber equation `Algebra.norm Base r = -1`.
The projective-injectivity half is now checked separately by
`fin3Coordinate0RowVec_projective_injective`,
`fin3Coordinate1RowVec_projective_injective`, and
`fin3Coordinate2RowVec_projective_injective`.  Lean also records the
support-forcing facts for coverage: anisotropy of a coordinate-axis pole
forces its axis coordinate to be nonzero, and orthogonality to that pole
forces the corresponding row coordinate to vanish.  These are the
`fin3Coordinate*Axis_anisotropic_coord_ne_zero` and
`fin3Coordinate*Axis_orthogonal_row_coord_zero` lemmas.  The three
representative normal-form packets
`fin3Coordinate0RowDiagonalQuotientRepresentativeNormalFormData`,
`fin3Coordinate1RowDiagonalQuotientRepresentativeNormalFormData`, and
`fin3Coordinate2RowDiagonalQuotientRepresentativeNormalFormData` now assemble
formula, injectivity, and coverage for all coordinate-axis positive poles.
The non-coordinate two-support positive-pole normal forms are now checked as
well.
For support `01`, `02`, and `12` poles, Lean defines
`fin3Support01PositivePoleRowFrame`,
`fin3Support02PositivePoleRowFrame`, and
`fin3Support12PositivePoleRowFrame`, with row representatives
`(-star a,1,r)`, `(-star b,r,1)`, and `(r,-star b,1)`.
The certificates
`fin3Support01RowDiagonalQuotientFormulaCertificate`,
`fin3Support02RowDiagonalQuotientFormulaCertificate`, and
`fin3Support12RowDiagonalQuotientFormulaCertificate` prove orthogonality to
the normalized two-coordinate pole and reduce nullity to
`Algebra.norm Base r = -(1+Algebra.norm Base a)` or
`Algebra.norm Base r = -(1+Algebra.norm Base b)`.  Their matching
`fin3Support*PositivePoleRowVec_projective_injective` lemmas provide the
injectivity half, and
`fin3Support01RowDiagonalQuotientRepresentativeNormalFormData`,
`fin3Support02RowDiagonalQuotientRepresentativeNormalFormData`, and
`fin3Support12RowDiagonalQuotientRepresentativeNormalFormData` assemble
formula, injectivity, and coverage.  The coverage proofs normalize arbitrary
orthogonal null rows into the displayed row families by using the fixed
nonzero coordinate of the row: coordinate `1` for support `01`, and
coordinate `2` for supports `02` and `12`.
The first reusable full-support normalization step is also checked:
`fin3Support012_scaled_orthogonal_row_relation` and
`fin3Support012PositivePole_orthogonal_row_relation` extract
`z 0 + z 1 * star a + z 2 * star b = 0` from orthogonality to a scaled or
chosen normalized full-support pole.  The pivot-`A` frame is now named by
`fin3Support012PivotAPositivePoleRowFrame`, and the symmetric pivot-`B` frame
is named by `fin3Support012PivotBPositivePoleRowFrame`.  Lean checks
orthogonality to the normalized pole, nonzero row vectors under the
corresponding nonzero pivot, projective injectivity, and diagonal
self-pairing for both pivot families.  The nonzero-pivot quotient-form formula
certificates are packaged as
`fin3Support012PivotARowDiagonalQuotientFormulaCertificate` and
`fin3Support012PivotBRowDiagonalQuotientFormulaCertificate`, both with
norm-fiber right side `-1/(1+N(a)+N(b))`.  Both nonzero-pivot branches now also
have raw projective coverage:
`fin3Support012PivotAPositivePoleRowVec_projective_surjective_raw` and
`fin3Support012PivotBPositivePoleRowVec_projective_surjective_raw` prove that
an arbitrary nonzero null row satisfying the full-support affine relation is
projectively represented by the corresponding pivot row family whenever the
selected pivot and `1+N(a)+N(b)` are nonzero.  The raw row-null-to-norm bridge
is also checked in both branches by
`fin3Support012PivotAPositivePoleRowVec_norm_eq_rhs_of_self_pairing_zero` and
`fin3Support012PivotBPositivePoleRowVec_norm_eq_rhs_of_self_pairing_zero`.
These pieces now assemble into the nonzero-pivot representative normal forms
`fin3Support012PivotARowDiagonalQuotientRepresentativeNormalFormData` and
`fin3Support012PivotBRowDiagonalQuotientRepresentativeNormalFormData`.  Lean
now reduces the both-simple-pivots-zero case to
`Fin3Support012MixedPivotTraceParameterSource`, whose adapter fills
`Fin3Support012MixedPivotRepresentativeNormalFormSource`, and checks
`fin3AnisotropicSupportChartRowDiagonalQuotientRepresentativeNormalFormData`,
which dispatches every positive-pole support chart to the appropriate
representative normal form once that trace source is supplied.  The
both-pivots-zero guard lemmas also show that the normalized full-support
diagonal expression is `-1`, hence nonzero, and that the two mixed pairings
`star a * b` and `star b * a` are nonzero in a full-support branch.
The mixed branch now has an explicit checked frame layer:
`fin3Support012MixedPivotTrace`, `fin3Support012MixedPivotSecondParam`, and
`fin3Support012MixedPivotPositivePoleRowFrame` name the trace, the second
orthogonalizing parameter, and the row frame.  Lean proves
`fin3Support012MixedPivotPositivePoleRowFrame_rowVec_orthogonal`, so every
row in this frame is orthogonal to the normalized pole, and
`fin3Support012MixedPivotPositivePoleRowFrame_basis0_self_pairing_eq`, so the
first mixed basis vector has the expected trace self-pairing when both simple
pivots vanish.  It now also proves the scalar cancellation lemmas
`fin3Support012MixedPivotSecondParam_mul_right` and
`fin3Support012MixedPivotTrace_starSecondParam_mul_left`, the mutual
orthogonality lemma
`fin3Support012MixedPivotPositivePoleRowFrame_basis0_basis1_pairing_eq_zero`,
and the negative-trace second-basis formula
`fin3Support012MixedPivotPositivePoleRowFrame_basis1_self_pairing_eq`.
The diagonal row-family formula is now checked as
`fin3Support012MixedPivotPositivePoleRowFrame_self_pairing_eq`, and the
corresponding null-row norm bridge
`fin3Support012MixedPivotPositivePoleRowVec_norm_eq_one_of_self_pairing_zero`
shows that a null row in the mixed frame has `Algebra.norm Base r = 1`,
provided the mixed trace is nonzero.
The same nonzero-trace hypothesis also gives
`fin3Support012MixedPivotSecondParam_ne_t_of_trace_ne` and
`fin3Support012MixedPivotPositivePoleRowFrame_rowVec_ne_zero`, so the mixed
frame rows are nonzero.  The row family is also projectively injective under
nonzero trace:
`fin3Support012MixedPivotPositivePoleRowVec_projective_injective`.
The visible-denominator chart now has raw projective coverage as
`fin3Support012MixedPivotPositivePoleRowVec_projective_surjective_raw_of_denom_ne_zero`:
any row satisfying the full-support affine orthogonality relation is
projectively represented by the mixed frame when `z_2-s z_1` is nonzero.
The exclusion lemma
`fin3Support012MixedPivotPositivePoleRowVec_denom_ne_of_null` proves that this
denominator condition is automatic for nonzero null rows under nonzero trace.
Consequently `fin3Support012MixedPivotRowDiagonalQuotientFormulaCertificate`
and `fin3Support012MixedPivotRowDiagonalQuotientRepresentativeNormalFormData`
now package the whole fixed-parameter mixed row normal form with norm-fiber
right side `1`.  The finite-field trace task is isolated by
`Fin3Support012MixedPivotTraceParameterSource`, whose adapter
`toRepresentativeNormalFormSource` fills the older mixed source obligation
once a trace-nonzero parameter is supplied.  The additional adapter
`Fin3Support012MixedPivotTraceParameterSource.ofTracePairingNondegenerate`
reduces that parameter choice to the scalar source
`StarHermitianTracePairingNondegenerate`: for every nonzero `c`, choose `t`
with `star t * star c + t * c != 0`.  The theorem
`finiteFieldQuadraticFrobeniusStar_tracePairingNondegenerate` supplies this
source for the quadratic finite-field Frobenius star, and
`StandardFin3AnisotropicPolaritySourceData.ofFiniteFieldFrobeniusSupportChartDispatch`
feeds the resulting dispatcher into the standard scalar-plane source route.
For a normalized pole `(1,a,b)`, use the
orthogonal basis `(-star a,1,0)` and `(-star b,0,1)`.  Its Gram entries are
`1+N(a)`, `1+N(b)`, and the mixed terms `star a * b` and `star b * a`; the
determinant is the anisotropic value `1+N(a)+N(b)`.  If `1+N(a) != 0`,
orthogonalize the second basis vector against the first and use the quotient
right side
`-1/(1+N(a)+N(b))` after using the scaled orthogonalized vector.  If
`1+N(b) != 0`, the symmetric pivot gives the same right side.  If both simple
pivots vanish, the checked guard lemmas show that the full-support pole is
still anisotropic and that the remaining source must use the nonzero mixed
pairing rather than claiming that anisotropy selects one of the two simple
pivots.  The checked dispatcher keeps the global row theorem inside the existing
`HermitianOrthogonalRowDiagonalQuotientFormulaCertificate` interface: no
square-root choice is needed, only norm-fiber surjectivity and
representative-level coverage.
The concrete order-two support-row model now also reaches the scalar-line
route: `finiteGF4HermitianOrthogonalityScalarPlaneSupportChartLineRoute`
combines those support-coordinate row charts with the starred determinant-pole
scalar-line certificate and inherits the positive-pole unital parameter and
double-count identity.

```text
HermitianOrthogonalRowNormFiberChartCertificate
HermitianOrthogonalRowProjectiveChartCertificate
HermitianOrthogonalRowFiniteFieldNormFiberChartData
HermitianOrthogonalRowFiniteFieldNormFiberParametrizationData
HermitianOrthogonalRowFiniteFieldNormFiberRawParametrizationData
OrthogonalUniquePoleLineCertificate
OrthogonalUniquePoleRawLineCertificate
OrthogonalUniquePoleRawScalarMultipleCertificate
OrthogonalUniquePolePairFormulaScalarMultipleCertificate.ofFin3HermitianCrossPole
OrthogonalUniquePolePairFormulaScalarMultipleCertificate.ofFin3HermitianCrossPoleNullPairNonorthogonal
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.ofFin3HermitianCrossPole
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute
RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.ofFin3HermitianCrossPole
```

The manuscript checklist now matches this formal route exactly.  The final
finite-field obligation is not a new application assumption: per nonisotropic
pole, produce the diagonalized row parametrization by a nonzero norm fiber;
per distinct null pair, produce the common nonisotropic scalar line and prove
uniqueness up to scalar.  When the proof is carried through a three-coordinate
Hermitian-dot model, the route-level `ofFin3HermitianCrossPole` constructors
replace that second pole-side obligation by the dot-form identification, star
laws, positive-representative nonzero lemma, and positivity of the starred
determinant pole.  The row-side coordinate target is now
`HermitianOrthogonalRowFiniteFieldNormFiberParametrizationData`: provide the
maps in both directions between the norm fiber and the Hermitian projective row
and prove the inverse laws.  The row-side formula target is
`HermitianOrthogonalRowFiniteFieldNormFiberRawParametrizationData`: provide the
raw vector formula, prove it is null and orthogonal to the chosen pole, and
then prove the inverse laws after quotienting.  The coordinate-facing form of
the second task is
now `OrthogonalUniquePoleRawLineCertificate`: construct the pole vector, prove
its positivity and raw orthogonality equations, and show that every other
common positive orthogonal representative is projectively equivalent to a
scalar multiple of it.  Lean then forgets this raw certificate to the stable
scalar-line interface used by the quotient proof.  The checked raw route
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivRawLineRoute`
now packages exactly these coordinate-facing inputs before forgetting to the
scalar-line route.  If the coordinate proof produces the multiplier itself,
`OrthogonalUniquePoleRawScalarMultipleCertificate` is the narrower target:
state the nonzero scalar `lam` and the equality
`D.vec = lam • poleVec`.  The sharp checked route
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberParamRawLineRoute`
combines the quotient-parametrized row and pole inputs, while
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowRawParamRawLineRoute`
accepts the raw row-vector formulas directly.  These routes import the `q+1`
row count from nonzero norm fibers, derive the `q^2` column count by
punctured-row double counting, and assemble the finite Hermitian unital
package.
The diagonalized version is now named separately:
`HermitianOrthogonalRowDiagonalFormulaCertificate` records the frame
`basis0,basis1`, the self-pairing reduction to a norm equation, nonzero row
vectors, and pole orthogonality; `rowVec_null` proves nullity from the norm
fiber equation.  The constructor
`HermitianOrthogonalRowDiagonalFormulaCertificate.ofRhsEqNegDiv` packages the
standard quotient choice `rho = -A/B`, proving the required vanishing equation
from `B != 0`.  The quotient-form version
`HermitianOrthogonalRowDiagonalQuotientFormulaCertificate` records this
`A + N(r)B` calculation directly, exposes the cancellation as
`HermitianOrthogonalRowDiagonalQuotientFormulaCertificate.rhs_self_pairing_zero`,
and now has a constructor deriving `rho != 0` from `A != 0`, `B != 0`, and
`rho = -A/B`,
and
`HermitianOrthogonalRowFiniteFieldNormFiberDiagonalQuotientParametrizationData`
adds the inverse maps, exposes direct cancellation/null-row/row-point accessors,
and forgets to the ordinary diagonal, raw-vector, quotient-row, and chart-data
targets.  The rank-two quotient routes now also forget directly to the
norm-fiber parametrization/raw-line route, so the general proof can keep the
row side in quotient-form coordinates until the final route conversion; they
also expose direct adapters to the rank-two support-profile realization and
scalar-plane positive-pole certificate.  The sharp scalar-multiple quotient
route now also exposes the incidence readouts directly: `q+1` boundary points
on every positive pole, `q^2` positive poles through every boundary point, a
unique common positive pole through two distinct boundary points, and the
corresponding common-pole cardinality-one statement.  The rank-two route
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalQuotientRawLineRoute`
now consumes this quotient-form row data directly and inherits the scalar-plane
certificate, boundary-chain package, positive-pole package, parameter theorem,
and double-count identities.  The pair-formula variants
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalQuotientPairFormulaRoute`
and
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalQuotientPairFormulaScalarMultipleRoute`
combine the same row target with fixed common-pole formula data; the
scalar-multiple variant is the sharpest current formal endpoint for the
general finite-field incidence proof.  It now has the route-level constructor
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalQuotientPairFormulaScalarMultipleRoute.ofFin3HermitianCrossPole`,
which consumes quotient-form row charts, the identification of the form with
the three-coordinate Hermitian dot product, star laws, nonzero positive
representatives, and positivity of the starred determinant pole; the
scalar-line and orthogonality parts are supplied automatically.  The sharper
`ofStandardFin3` constructor also fills the null-pair input from the normalized
support-chart cover, leaving quotient-form row charts and quotient-cardinality
data as the remaining route-level inputs.  Late adapters
also forget these quotient-form pair-formula routes to the ordinary diagonal
pair-formula route ladder.  `HermitianOrthogonalRowFiniteFieldNormFiberDiagonalParametrizationData`
adds the inverse row map and forgets to the raw-vector parametrization target,
while `RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalRawLineRoute`
is the closest checked endpoint to the paper proof.
The pole side now has the matching formula-facing endpoint:
`OrthogonalUniquePolePairFormulaCertificate` stores a fixed common-pole vector
formula `F(x,y)` and proves the raw-line certificate from it, while
`OrthogonalUniquePolePairFormulaScalarMultipleCertificate` records the sharper
nonzero scalar-multiple uniqueness proof.  The rank-two route
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaRoute`
combines diagonal row formulas with this fixed pair formula for the common
pole, and
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute`
keeps the sharper scalar-multiple certificate at the top before forgetting to
the ordinary pair-formula route; it has the matching constructor
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.ofFin3HermitianCrossPole`
for ordinary diagonal row charts, and an `ofStandardFin3` constructor that
fills the null-pair certificate from the normalized support-chart cover.  The
norm-fiber/raw-coordinate routes, raw
row-vector formula route, ordinary and quotient diagonal raw-line routes,
pair-formula routes, and scalar-multiple refinements now expose the same
realization/certificate adapters and direct incidence readouts: `q+1`
boundary points on every positive pole, `q^2` positive poles through every
boundary point, unique common positive pole through two distinct boundary
points, and common-pole cardinality one.
The same direct realization/certificate adapters and incidence readouts are
now exposed one level earlier for the row-projective-chart/scalar-line,
norm-fiber-row/scalar-line, and diagonalized row-equivalence/scalar-line
routes.  The projective-row-chart line route also has
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.ofFin3HermitianCrossPole`,
the norm-fiber row-chart line route has
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.ofFin3HermitianCrossPole`,
and the diagonalized row-equivalence line route has
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofFin3HermitianCrossPole`.
The same row-equivalence route now also accepts direct norm-fiber
parametrization data, raw-vector parametrization data, ordinary diagonal row
parametrizations, or quotient-form diagonal row parametrizations through the
corresponding
`ofParametrizationDataFin3HermitianCrossPole`,
`ofRawParametrizationDataFin3HermitianCrossPole`,
`ofDiagonalParametrizationDataFin3HermitianCrossPole`, and
`ofDiagonalQuotientParametrizationDataFin3HermitianCrossPole` constructors.
The checked order-two support-chart line route now uses the projective-chart
constructor, and after the concrete null-pair theorem below it enters through
the null-pair variant of that constructor.  The higher row-chart endpoints
expose the same determinant-pole constructor path for future finite-field
normal-form proofs.
After the Lagrange reduction, the same route surfaces also have
null-pair-nonorthogonality constructors:
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.ofFin3HermitianCrossPoleNullPairNonorthogonal`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.ofFin3HermitianCrossPoleNullPairNonorthogonal`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofFin3HermitianCrossPoleNullPairNonorthogonal`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.ofFin3HermitianCrossPoleNullPairNonorthogonal`,
and
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalQuotientPairFormulaScalarMultipleRoute.ofFin3HermitianCrossPoleNullPairNonorthogonal`.
The row-equivalence route also exposes the same reduction through the
convenience adapters
`ofParametrizationDataFin3HermitianCrossPoleNullPairNonorthogonal`,
`ofRawParametrizationDataFin3HermitianCrossPoleNullPairNonorthogonal`,
`ofDiagonalParametrizationDataFin3HermitianCrossPoleNullPairNonorthogonal`,
and
`ofDiagonalQuotientParametrizationDataFin3HermitianCrossPoleNullPairNonorthogonal`.
These constructors move the route-level pole obligation from an arbitrary
positive-pole membership proof for the determinant vector to the single
finite Hermitian fact that distinct null rows are not orthogonal.
Lean now also records the Hermitian Lagrange identity for that pole:
`fin3HermitianCrossPole_self_dot` identifies its self-pairing with the
two-row Gram determinant, and
`fin3HermitianCrossPole_self_dot_ne_zero_of_null_pairings_ne_zero` shows that
for null rows it is nonisotropic once the two cross-pairings are nonzero.
The reusable constructor
`OrthogonalUniquePolePairFormulaScalarMultipleCertificate.ofFin3HermitianCrossPoleNullPairNonorthogonal`
packages this reduction: after identifying the form with the standard
three-coordinate Hermitian dot product, supplying the star laws, and recognizing
nonzero self-pairing as the chosen positive stratum, the remaining pole-side
input is exactly the finite Hermitian null-pair nonorthogonality fact
`h(R,Q) != 0` for distinct null projective rows.
The Lagrange step has also been factored out directly:
`fin3HermitianNullPair_nonorthogonal_of_crossPole_anisotropic` turns
determinant-pole anisotropy for distinct null rows into null-pair
nonorthogonality.  The reverse direction is also named:
`fin3HermitianCrossPole_self_dot_ne_zero_iff_null_pair_ne_zero`
states that, for null rows in the standard Fin3 Hermitian dot model, the
starred determinant pole is nonisotropic exactly when the Hermitian
cross-pairing is nonzero; and
`fin3HermitianCrossPole_anisotropic_of_nullPairNonorthogonalityCertificate`
packages the certificate-to-pole-anisotropy direction.  In geometric form this
is the same Witt-index-one rigidity statement packaged as
`NullOrthogonalRigidityCertificate`; in the route-facing form it is
`NullPairNonorthogonalityCertificate`.  Lean now has adapters in both
directions between these two certificate forms, plus
`nullPairNonorthogonalityCertificate_nonempty_iff_nullOrthogonalRigidityCertificate_nonempty`,
so the general finite-field proof may target whichever statement is cleaner.
The companion constructor
`OrthogonalUniquePolePairFormulaScalarMultipleCertificate.ofFin3HermitianCrossPoleNullPairCertificate`
consumes such a certificate directly, and
`OrthogonalUniquePolePairFormulaScalarMultipleCertificate.ofFin3HermitianCrossPoleNullOrthogonalRigidity`
accepts the geometric rigidity form without an explicit manual conversion.
The same direct-rigidity entry point is now available at the route surfaces:
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.ofFin3HermitianCrossPoleNullOrthogonalRigidity`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.ofFin3HermitianCrossPoleNullOrthogonalRigidity`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofFin3HermitianCrossPoleNullOrthogonalRigidity`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.ofFin3HermitianCrossPoleNullOrthogonalRigidity`,
and
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalQuotientPairFormulaScalarMultipleRoute.ofFin3HermitianCrossPoleNullOrthogonalRigidity`.
At the projective-row level this has also been bundled into the compact target
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartRigidityRoute`:
it stores the Hermitian scalar-plane model, quotient cardinality profile, one
projective row chart for each nonisotropic pole, the null-orthogonal rigidity
certificate, and the Fin3 Hermitian coordinate laws.  Its conversion methods
produce the row-chart/scalar-line route, the vector route, the intrinsic
scalar-plane certificate, the support-profile realization, and the
positive-pole unital package.  It also exposes the boundary-chain package,
double-count identity, row count, column count, unique-pole law, and
common-pole cardinality-one readouts directly.  The constructor
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartRigidityRoute.ofStandardFin3`
fills the null-rigidity field automatically from the normalized Fin3
support-chart cover.
The coordinate-sharper compact target is
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartRigidityRoute`:
it replaces each projective row chart by a norm-fiber row chart, keeps the
same null-orthogonal rigidity certificate and coordinate laws, forgets to the
projective-row compact route, and also produces the norm-fiber row route,
vector route, intrinsic scalar-plane certificate, support-profile realization,
positive-pole unital package, boundary-chain package, double-count identity,
row count, column count, unique-pole law, and common-pole cardinality-one
readouts.  Its `ofStandardFin3` constructor likewise fills null rigidity from
the support-chart cover, leaving the finite theorem's remaining proof
obligations concentrated on quotient-cardinality realization and row
parametrization.
The same named-certificate pattern is now available at route level for the
projective-row-chart, norm-fiber-row-chart, row-equivalence, ordinary
diagonal pair-formula, and sharp quotient-form diagonal pair-formula endpoints
via
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowProjectiveChartLineRoute.ofFin3HermitianCrossPoleNullPairCertificate`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberChartLineRoute.ofFin3HermitianCrossPoleNullPairCertificate`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowNormFiberEquivLineRoute.ofFin3HermitianCrossPoleNullPairCertificate`,
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalPairFormulaScalarMultipleRoute.ofFin3HermitianCrossPoleNullPairCertificate`,
and
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityRowDiagonalQuotientPairFormulaScalarMultipleRoute.ofFin3HermitianCrossPoleNullPairCertificate`.
The corresponding `ofStandardFin3` constructors on the ordinary and
quotient-form diagonal scalar-multiple routes now discharge that named
certificate automatically from the support-chart cover.  The ordinary and
sharp quotient-form diagonal routes also have `ofStandardFin3Form`
constructors, which fix `fin3ProjectiveHermitianForm` internally from the
star laws.  The standard finite-style polarity split is now named
`fin3AnisotropicPolarityStrata`: its negative slot is the standard null
predicate and its positive slot is the standard anisotropic predicate.  The
sharp quotient-form route has `ofStandardFin3AnisotropicPolarity`, which fixes
this split and its positive-stratum recognition laws internally.  Thus the
remaining general finite-field work is concentrated on the scalar-plane
quotient cardinalities and row parametrizations rather than on a separate
ambient-form, polarity, or pole-side null-pair theorem.  The quotient
cardinality side has now been split out as its own reusable bridge:
`stableProjectivePoint_card_eq_of_rep_card_mul_units` proves that a
scale-stable projective stratum has the expected quotient cardinality once
the representative stratum has cardinality `target * |K^x|` and scalar
rescaling is free.  The object-form wrapper
`StableProjectiveQuotientCardinalityData` stores those hypotheses and returns
the quotient count, while
`StandardFin3AnisotropicPolarityQuotientCardinalityData` packages the
boundary and standard-anisotropic positive-pole instances needed by the sharp
route.  The generic Fin3 scalar-action lemma
`fin3_smul_eq_smul_of_ne_zero` now proves scalar-freeness for every nonzero
three-coordinate row, and the standard null and anisotropic specializations
discharge the freeness fields automatically.  Therefore
`StandardFin3AnisotropicPolarityRepresentativeCountData` is the named
cardinality-side target: it stores the boundary and positive-pole
representative fintypes, quotient fintypes, and the two representative count
equations.  Its `toQuotientCardinalityData` adapter, and the lower-level
`StandardFin3AnisotropicPolarityQuotientCardinalityData.ofRepresentativeCounts`,
build the standard cardinality packet.  The finite-field cardinality target
is now specifically to construct this representative-count packet.
On the row side, quotient-form diagonal parametrization data now expose
`rowEquiv` directly, so the expected finite-field proof can present the
orthogonal row as an equivalence from a nonzero norm fiber to the intrinsic
projective row cut out by `h(P,C)=0`.  Conversely, `ofRowEquiv` now constructs
the quotient-form row data from exactly that equivalence together with the
formula and norm-fiber finiteness.  The route-level constructor
`ofStandardFin3AnisotropicPolarityRowEquiv` then consumes the per-pole
formula/equivalence packages directly, after the standard form and
anisotropic polarity have already been fixed.  The same route namespace now
packages those exact remaining inputs as
`StandardFin3AnisotropicPolarityRowEquivData`: a single object carrying the
boundary and positive-pole quotient finiteness/cardinality profile, the
decidable orthogonality relation, and each positive pole's quotient-form
formula, norm-fiber finiteness, row equivalence, and forward-map
compatibility proof.  Its `toRoute` adapter converts the checklist directly
to the sharp standard-anisotropic route.  Its `ofQuotientCardinalityData`
constructor fills the quotient finiteness/cardinality fields from the
separate cardinality packet, leaving the row formula/equivalence data as the
next independent obligation.  Its `ofRepresentativeCountData` constructor
skips the intermediate cardinality packet and consumes the named
representative-count target directly.  Finally,
`StandardFin3AnisotropicPolaritySourceData` bundles this
representative-count target together with decidable orthogonality and every
per-pole formula/equivalence input; its `toRowEquivData` and `toRoute`
adapters make the open standard finite-field theorem a single source-object
realization problem.  The support arithmetic now supplies aggregate
representative totals
`finiteHermitianNullBoundaryRepresentativeTotal` and
`finiteHermitianAnisotropicRepresentativeTotal`, together with quotient
identities multiplying the total projective support counts by the projective
scalar-fiber total.  These identities are threaded through the norm-map and
signed-equation witness layers, and
`finiteHermitianScalarUnits_card_eq_projectiveScalarFiberTotal` converts the
rank-two finite scalar unit group cardinality to the same scalar-fiber total.
The constructor
`StandardFin3AnisotropicPolarityRepresentativeCountData.ofAggregateRepresentativeTotals`
then packages actual aggregate null and anisotropic representative-count
proofs as the named representative-count target required by the standard
route.  The source-level constructor
`StandardFin3AnisotropicPolaritySourceData.ofAggregateRepresentativeTotals`
then combines those aggregate counts with decidable orthogonality and the
per-pole formula/equivalence data directly.
There is also an equivalence-based cardinality source object,
`StandardFin3AnisotropicPolarityAggregateRepresentativeEquivData`, for the
form in which the eventual finite-field proof is expected to arrive: provide
finite aggregate model carriers for the null and anisotropic representative
strata, equivalences from the actual representative strata to those carriers,
and cardinality proofs for the carriers.  Its `toRepresentativeCountData`
adapter produces the named representative-count packet without asking future
callers to manipulate raw cardinality equations directly.  Its
`ofChartRepresentativeModelCards` constructor now fixes those carriers to the
normalized null and anisotropic chart-plus-unit models and supplies the
checked representative equivalences automatically; the remaining cardinality
input is the finite-field count of those explicit model carriers.  The sharper
`ofNormalizedChartCards` constructor reduces this once more to the two
normalized support-chart carrier cardinalities, using the scalar-unit
cardinality and normalized-chart representative identities internally.
The component packet `FiniteHermitianNormalizedSupportChartCardData` records
the individual normalized support-fiber counts, proves the total null and
anisotropic chart counts, and `ofNormalizedChartCardData` feeds that packet
directly into the aggregate representative-equivalence route.
The arithmetic below this packet is now split into checked base/scalar
norm-fiber slices for the normalized support charts.  The constructor
`FiniteHermitianNormalizedSupportChartNormEquivData.ofNormStar` builds the
starred-equation bridge from `x * star x = algebraMap (Algebra.norm x)`, and
`cardDataOfNormStar` turns that identity into the component-cardinality packet.
The standard quadratic finite-field Frobenius star is now named as
`finiteFieldQuadraticFrobeniusStar`; `finiteFieldQuadraticNormExponent`
proves the `q+1` exponent reduction,
`finiteFieldQuadraticFrobeniusStar_starstar`,
`finiteFieldQuadraticFrobeniusStar_zero`,
`finiteFieldQuadraticFrobeniusStar_mul`, and
`finiteFieldQuadraticFrobeniusStar_sub` provide the basic star laws,
`finiteFieldQuadraticFrobeniusStar_norm` proves the norm-star identity, and
`finiteFieldQuadraticFrobeniusCardDataOfNormStar` instantiates this
component-cardinality packet for the standard star.
The row-equivalence checklist and the final source-data object now both have
`ofAggregateRepresentativeEquivData` constructors and direct
`ofNormalizedChartCardData` constructors, so either the equivalence-based
cardinality input or the component card packet can be combined with decidable
orthogonality and the per-pole norm-fiber row equivalences in one step.
They also now have matching `ofNormalizedChartCardDataAndRowPointBijective`
constructors, so the remaining row-side obligation can be stated directly as
bijectivity of each canonical `(rowFormula C).toRowPoint` map.
The row parametrization layer also has
`HermitianOrthogonalRowFiniteFieldNormFiberDiagonalQuotientParametrizationData.ofRowPointBijective`,
so a future finite-field proof may present bijectivity of the canonical
`formula.toRowPoint` map instead of hand-assembling the equivalence and
forward-map equality separately.  The quotient-form formula namespace now also
records the two-way bridge between equality of `toRowPoint` values and
projective equivalence of the underlying diagonal row representatives, plus
injectivity, surjectivity, and bijectivity criteria from representative-level
row-normal-form injectivity and coverage.  The wrapper
`HermitianOrthogonalRowDiagonalQuotientRepresentativeNormalFormData` packages
that representative proof shape and converts it to the quotient-form diagonal
parametrization data used by the route constructors.  The row-equivalence and
source-data layers now also have
`ofNormalizedChartCardDataAndRepresentativeNormalForms` constructors, so the
normalized cardinality packet can be combined directly with one representative
normal form per positive pole.  At the source level,
`ofNormStarAndRepresentativeNormalForms` derives that normalized cardinality
packet from a norm-star identity before consuming the same per-pole
representative normal forms.  In the concrete quadratic finite-field setting,
`ofFiniteFieldFrobeniusRepresentativeNormalForms` installs the Frobenius star
and uses the checked Frobenius star-law and norm-star bridge internally.
On the null-representative side, the normalized support charts now have
checked nonzero and null-vector readouts.  The carrier
`Fin3NormalizedNullRepresentativeModel` packages a normalized chart and a
scalar unit, `toRepresentative` maps it into the standard Fin3 null
representative stratum, and `toRepresentative_surjective` proves that every
standard Fin3 null representative is represented by such chart-plus-scalar
data.  The new `toRepresentative_injective` theorem proves the normalized
chart-plus-unit data are unique, and `representativeEquiv` packages the
resulting equivalence with the standard Fin3 null representative stratum.
The normalized null chart and chart-plus-unit model also have explicit finite
carrier equivalences and `Fintype` instances over finite scalar fields.
The positive-representative side has the parallel normalized anisotropic
support chart model: `Fin3AnisotropicRepresentativeModel` maps chart-plus-unit
data into the standard Fin3 anisotropic representative stratum, with
`toRepresentative_surjective`, `toRepresentative_injective`, and
`representativeEquiv` identifying this model with all standard Fin3 positive
representatives.  Its normalized chart and representative-model carriers also
have explicit finite carrier equivalences and `Fintype` instances.
The source-data namespace now also exposes the endpoint readouts directly:
`toCertificate`, `toRealization`, `toScalarPlaneCertificate`,
`toBoundaryChainUnitalPackage`, `toPositivePoleUnitalPackage`, and
the boundary-chain and positive-pole double-count identities.  It also exposes
the endpoint incidence readouts:
`orthogonalBoundaryPointsOnPole_card`,
`orthogonalPositivePolesThroughPoint_card`, `uniquePole_through_pair`, and
`orthogonalCommonPolesThroughPair_card`.  Thus a realized source object
immediately produces the scalar-plane certificate, realization, boundary-chain
unital package, positive-pole unital package, finite Hermitian double-count
identities, row and column counts, and the unique/common-pole laws.
The generic same-support normal-form calculations are now checked for all
three two-coordinate charts: `fin3Support01`, `fin3Support02`, and
`fin3Support12`, together with their self-norm and norm-map nonorthogonality
lemmas, prove that distinct normalized rows in the same `-1` norm fiber are
not Hermitian-orthogonal.  The ordered mixed pairings among these three
two-coordinate support charts are also checked generically:
`fin3HermitianDot_support01_support02_ne_zero`,
`fin3HermitianDot_support02_support01_ne_zero`,
`fin3HermitianDot_support01_support12_ne_zero`,
`fin3HermitianDot_support12_support01_ne_zero`,
`fin3HermitianDot_support02_support12_ne_zero`, and
`fin3HermitianDot_support12_support02_ne_zero`.
The normalized full-support chart `fin3Support012` is now also checked at the
formula level.  Its ordered pairings against `fin3Support01` and
`fin3Support02` have nonzero lemmas under the full-support null equation and
the corresponding two-coordinate `-1` norm equation:
`fin3HermitianDot_support012_support01_ne_zero`,
`fin3HermitianDot_support01_support012_ne_zero`,
`fin3HermitianDot_support012_support02_ne_zero`, and
`fin3HermitianDot_support02_support012_ne_zero`, together with the
support-`12` cases
`fin3HermitianDot_support012_support12_ne_zero` and
`fin3HermitianDot_support12_support012_ne_zero`.
The full-support/full-support normal-form case is also checked:
`fin3HermitianDot_support012_support012_ne_zero_of_ne` proves that two
normalized full-support null rows with distinct affine coordinates cannot be
Hermitian-orthogonal, using the determinant split and the null equations.
The equivalent gluing-facing statement is
`fin3HermitianDot_support012_support012_eq_zero_iff_eq`: for normalized
full-support null rows, orthogonality is exactly affine-coordinate equality.
The support cases are now glued into the wrapper
`Fin3NormalizedNullSupportChart.hermitianDot_ne_zero_of_vec_ne`, which states
that distinct normalized support-chart representatives are never
Hermitian-orthogonal.
The quotient-level landing zone is now reached for standard Fin3 Hermitian
forms.  `fin3NormalizedNullSupportChartCoverCertificate` assigns a normalized
support chart to every nonzero null representative, records the nonzero scalar
comparison with the chart vector, and proves that equal chart vectors imply
projective equivalence.  The direct constructors
`fin3NullPairNonorthogonalityCertificate` and
`fin3NullOrthogonalRigidityCertificate` turn this cover and the checked
support-chart algebra into the usual null-pair nonorthogonality and rigidity
certificates.  This replaces both the order-two two-coordinate support proof
and the full-support cases by field-level normal-form algebra on the
null-rigidity side.
The standard three-coordinate form itself is now packaged generically as
`fin3ProjectiveHermitianForm`: under the explicit star laws used by the
finite-route interfaces, its Hermitian form is `fin3HermitianDot` and its zero
vector is `0`.  The remaining finite scalar-plane construction therefore
does not need to rebuild the ambient Hermitian form, only the polarity
quotients, cardinality realizations, and row parametrizations.
Thus any proof that reaches one of those line-based route objects can
immediately read off the support-profile realization, scalar-plane certificate,
row count, column count, unique-pole law, and common-pole cardinality-one
statement without first descending to the raw-coordinate route.
The object-form package route
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute` now exposes
the same endpoint readouts as well: once a positive-pole unital package is
identified with quotient-level Hermitian orthogonality, Lean immediately
produces the support-profile realization, scalar-plane certificate,
boundary-chain package, row and column counts, unique-pole law, and
common-pole cardinality-one theorem.
The determinant core of that pair formula is now checked:
`fin3Cross x y` is the alternating three-coordinate vector and
`fin3Cross_swap_apply`, `fin3Cross_swap`, and `fin3Cross_self` record its
antisymmetry and self-vanishing, while `fin3Dot_left_cross` and
`fin3Dot_right_cross` prove that it is dot-orthogonal to both inputs.  This
has now been transported through the Hermitian convention:
`fin3HermitianDot x p = Σ x_i star p_i`,
`fin3HermitianCrossPole x y` is the coordinatewise star of `fin3Cross x y`,
and `fin3HermitianDot_left_crossPole`,
`fin3HermitianDot_right_crossPole` prove Hermitian orthogonality from the
single involution law `star (star a)=a`.  Its nonzero condition is now also
separated cleanly: `fin3Cross_eq_zero_projectivelyEquivalent` proves that a
zero alternating product forces scalar dependence of nonzero rows, and
`fin3Cross_eq_zero_of_projectivelyEquivalent` proves the converse, and
`fin3Cross_eq_zero_iff_projectivelyEquivalent` packages the nonzero-row
equivalence; `fin3Cross_ne_zero_of_not_projectivelyEquivalent` gives the
contrapositive.  The same raw determinant block now also contains the
scalar-line uniqueness calculation:
`fin3Cross_cross_left_eq_dot_smul_sub` is the vector-triple-product identity,
`fin3ProjectivelyEquivalent_cross_of_dot_orthogonal` says that every nonzero
vector dot-orthogonal to both rows lies on the alternating-product line when
that line is nonzero, and
`fin3ProjectivelyEquivalent_cross_of_not_projectivelyEquivalent_dot_orthogonal`
specializes this to projectively distinct nonzero rows.
The starred pole inherits this nonzeroness through
`fin3HermitianCrossPole_ne_zero_of_not_projectivelyEquivalent` under the
involution and zero-preservation laws for star.  The raw scalar-line theorem
also lifts through the Hermitian star:
`fin3HermitianCrossPole_projectivelyEquivalent_of_hermitian_orthogonal` and
`fin3HermitianCrossPole_projectivelyEquivalent_of_not_projectivelyEquivalent_hermitian_orthogonal`
show that a nonzero vector Hermitian-orthogonal to two projectively distinct
rows lies on the starred determinant-pole line, assuming the star operation is
involutive, zero-preserving, and multiplicative.  In the concrete `F_4^3`
standard model, `finiteGF4HermitianForm_h_eq_fin3HermitianDot` identifies the
model form with this Hermitian dot product,
`finiteGF4HermitianCrossPole_left_orthogonal`,
`finiteGF4HermitianCrossPole_right_orthogonal` give the same pole
orthogonality equations inside the checked finite model, and
`finiteGF4HermitianCrossPole_ne_zero_of_not_projectivelyEquivalent` gives the
concrete nonzero-pole result for projectively distinct inputs.  The first
nonisotropy cases are also checked: for same-support distinct null pairs,
`finiteGF4HermitianCrossPole_anisotropic_of_support01_support01`,
`finiteGF4HermitianCrossPole_anisotropic_of_support02_support02`, and
`finiteGF4HermitianCrossPole_anisotropic_of_support12_support12` show that the
starred determinant pole is the complementary coordinate anisotropic
direction.  The mixed-support cases are now checked as well:
`finiteGF4HermitianCrossPole_anisotropic_of_support01_support02`,
`finiteGF4HermitianCrossPole_anisotropic_of_support01_support12`, and
`finiteGF4HermitianCrossPole_anisotropic_of_support02_support12` prove
full-support anisotropy.  The characteristic-two facts
`finiteGF4_neg_eq_self`, `finiteGF4_fin3Cross_comm`, and
`finiteGF4_fin3HermitianCrossPole_comm` transport those results to the reversed
orders; `finiteGF4_fin3Cross_comm` is now just generic antisymmetry plus
`-a=a` in the order-two scalar model.  These support cases now assemble into
`finiteGF4HermitianCrossPole_anisotropic_of_null_not_equivalent`, which proves
that every distinct concrete null pair has a chosen-positive starred
determinant pole.  The explicit scalar-line uniqueness theorem
`finiteGF4HermitianCrossPole_common_positive_scalarMultiple_raw` now proves
representative-level uniqueness directly: Hermitian orthogonality to a
candidate pole is discharged by the generic Hermitian scalar-line lemma above.
The public wrapper
`finiteGF4HermitianCrossPole_common_positive_scalarMultiple` exposes this
same raw determinant proof, and
`OrthogonalUniquePolePairFormulaScalarMultipleCertificate.ofFin3HermitianCrossPole`
is the reusable constructor that turns this standard three-coordinate
Hermitian-dot setup into the pair-formula scalar-multiple interface once
positivity/nonisotropy of the starred determinant pole is supplied.  The
companion constructor
`OrthogonalUniquePolePairFormulaScalarMultipleCertificate.ofFin3HermitianCrossPoleNullPairNonorthogonal`
uses the Hermitian Lagrange identity to replace that positivity input by the
null-pair nonorthogonality fact plus the chosen-stratum recognition of nonzero
self-pairing.  In the concrete order-two model, Lean now proves
`finiteGF4HermitianNullPair_nonorthogonal`: distinct null projective
representatives have nonzero Hermitian pairing.  This proof uses the
support-case determinant-pole anisotropy theorem together with the Hermitian
Lagrange identity.  The
named certificate `finiteGF4HermitianNullPairNonorthogonalityCertificate`
packages this theorem for reuse.  The
order-two certificate `finiteGF4HermitianCrossPolePairFormulaScalarMultipleCertificate`
is now an instance of the named-certificate constructor, and the concrete
`finiteGF4HermitianOrthogonalityScalarPlaneSupportChartLineRoute` applies the
projective-row-chart named-certificate route-level constructor to the checked
support-coordinate row charts.

The broader quotient-incidence package is represented first in intrinsic
boundary-chain language by `FiniteHermitianBoundaryChainUnitalPackage`:
incidence is fixed to `BoundaryChainIncidence`, the row and column counts live
on `BoundaryPointsOnChain` and `PositivePolesThroughBoundaryPoint`, and the
common-pole subtype has cardinality `1` for distinct boundary points.  Lean
then forgets this CH2-native package to
`FiniteHermitianPositivePoleUnitalPackage` and recovers the unital double-count
identity.

The support-profile realization layer is
`FiniteHermitianPositivePoleUnitalRealization`.  A realization supplies the
actual quotient-level incidence relation between null boundary points and
chosen positive poles, proves that the quotient cardinalities match the
support profile, proves the `q+1` and `q^2` row/column counts, and proves the
unique positive pole through two distinct boundary points.  Lean then converts
it to `FiniteHermitianPositivePoleUnitalPackage` and recovers the unital
double-count identity.  Conversely, any positive-pole unital package whose
parameter and point/pole cardinalities match the profile converts back to a
support-profile realization.  For a rank-two finite-field extension the named target
is `RankTwoFiniteFieldPositivePoleUnitalRealizationTarget`; the certificate
endpoint is `RankTwoFiniteFieldPositivePoleUnitalCertificate`, which converts
immediately to the positive-pole unital package.  The scalar-plane endpoint
`RankTwoFiniteFieldScalarPlanePositivePoleUnitalCertificate` fixes the carrier
to `Scalar^3` and stores the Hermitian form and chosen polarity strata together
with the same certificate.  The sharper intrinsic endpoint
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityCertificate` fixes the
incidence relation itself to quotient-level Hermitian orthogonality `h(P,C)=0`
on `Scalar^3`; it asks only for the corresponding quotient cardinalities,
row/column counts, and unique-pole law before converting back to the
boundary-chain package, scalar-plane certificate, and positive-pole package.
It also has an adapter from a positive-pole unital package plus an
incidence-equivalence proof, which
separates the future general proof into unital-count construction and
identification with intrinsic Hermitian orthogonality.  The unique-pole part
has also been isolated as representative-level linear algebra:
`OrthogonalUniquePoleVectorRoute` constructs the common chosen-positive
orthogonal representative for two non-projectively-equivalent null
representatives and proves uniqueness up to projective scale; Lean descends
this to the quotient-level unique-pole law.  A reverse compatibility adapter
`OrthogonalUniquePoleVectorRoute.ofQuotientUniquePole` lets an already checked
quotient unique-pole theorem choose representatives and inhabit the same
interface.  The rank-two wrapper
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityVectorRoute` combines that
vector route with the quotient cardinality profile and the row/column counts,
then converts to the intrinsic certificate.  The order-two
`finiteGF4HermitianCrossPoleUniquePoleVectorRoute` now supplies the explicit
starred determinant-pole vector route, and
`finiteGF4HermitianOrthogonalityScalarPlaneVectorRoute` uses it for the
checked `F_4/F_2` scalar-plane model.  The older
`finiteGF4HermitianOrthogonalityUniquePoleVectorRoute` remains as the reverse
adapter from the quotient unique-chain theorem.  The named package route
`RankTwoFiniteFieldScalarPlaneHermitianOrthogonalityPackageRoute` stores those
two proof blocks as a single object and exposes the associated sharper
certificate, package, parameter, and cardinality identity.  The concrete
order-two route `finiteGF4HermitianOrthogonalityScalarPlanePackageRoute` fills
this object-form interface from the checked positive-pole package.  The
concrete order-two
certificate `finiteGF4HermitianOrthogonalityScalarPlaneCertificate` inhabits
this sharper endpoint over `ZMod 2` and `GaloisField 2 2`, using the checked
rank-two finrank, `F_4/F_2` quotient cardinalities, and intrinsic orthogonality
row/column/unique-pole laws.  The adapter-built certificate
`finiteGF4HermitianOrthogonalityScalarPlaneCertificateOfPackage` verifies the
same endpoint can also be reached from the checked positive-pole package plus
the definitional incidence identification.  The order-two
case is now a checked instance of the same interface:
`finiteGF4HermitianOrthogonalityPositivePoleUnitalRealization` realizes the
support profile produced by `finiteGF4SignedNormEquationWitness` using the
intrinsic quotient-level equation `h(z,p)=0`.

The checked order-two sanity instance is:

```text
finiteHermitianOrderTwoNormMapSupportWitness
```

It has empty full-support null and two-coordinate anisotropic norm-value
slots, which is exactly the support collapse seen in the `F_4/F_2` model.
The concrete `F_4/F_2` support witness is:

```text
finiteGF4NormMapSupportWitness
```

Here the norm fiber and projective scalar fiber are both the actual nonzero
scalar group `finiteGF4Scalarˣ`, whose cardinality is already checked to be
`3`.
The witness totals are tied back to the concrete quotient model by
`finiteGF4NormMapSupportWitness_nullBoundarySupportTotal_eq_projective_card`
and
`finiteGF4NormMapSupportWitness_anisotropicSupportTotal_eq_projective_card`,
so the norm-map support arithmetic agrees with the actual null-boundary and
chosen-positive projective point types.
At the abstract witness level,
`FiniteHermitianNormMapSupportWitness.supportTotalIncidenceIdentity_from_witness`
also proves the finite unital support double count, and the concrete
`finiteGF4NormMapSupportWitness_supportTotalIncidenceIdentity` specializes it
to the checked `F_4/F_2` witness.

The concrete semantic `F_4/F_2` equation witness is also checked:

```text
finiteGF4NormMapEquationWitness
```

Its norm-one and nonzero scalar fibers are actual subtypes of
`finiteGF4HermitianNorm` and the nonzero predicate, transported through
`finiteGF4NormOneSubtypeEquivUnits` and
`finiteGF4NonzeroSubtypeEquivUnits`.  Its order-two signed norm-value slots
are the singleton/empty equation subtypes transported through
`finiteGF4NormValueOneSubtypeEquivPUnit`,
`finiteGF4FalsePairSubtypeEquivEmpty`, and
`finiteGF4TripleOneSubtypeEquivPUnit`.
The readouts
`finiteGF4NormMapEquationWitness_nullBoundarySupportTotal_eq_projective_card`,
`finiteGF4NormMapEquationWitness_anisotropicSupportTotal_eq_projective_card`,
and `finiteGF4NormMapEquationWitness_supportTotalIncidenceIdentity` show that
the semantic witness recovers the same quotient-cardinality bridge and support
double count.

The concrete signed `F_4/F_2` equation witness is now checked as well:

```text
finiteGF4SignedNormEquationWitness
```

It uses the base norm-value carrier `finiteGF4BaseNormValue := ZMod 2`, the
base norm `finiteGF4HermitianBaseNorm`, and explicit `ZMod 2` singleton/empty
equivalences for the five signed diagonal equation slots.  In Lean the concrete
signed witness is assembled from `finiteGF4BaseNormFiberWitness` and
`finiteZMod2BaseNormValueEquationWitness`; packet-level readouts identify the
two scalar fibers as three-element types and the five base equation slots as
the order-two `1,0,1,0,1` pattern.  Its projections to
the semantic and support witness layers recover the same null-boundary total,
anisotropic positive-pole total, quotient-cardinality bridge, and support
double-count readouts as the concrete support and semantic witnesses.  Thus
the order-two endpoint is no longer merely a support sanity check: the signed
norm-value equations themselves are realized in the concrete Hermitian scalar
model.
There is now also a cardinality-only generic witness:

```text
finiteHermitianCardinalityNormMapSupportWitness
```

For each `q >= 2`, it fills the witness fields with finite types of the
expected sizes and recovers the null-boundary total, anisotropic positive-pole
total, and support-level incidence identity.  This is only an arithmetic
model; the actual finite-field step is still to identify the scalar finite
types with norm fibers and norm-surjectivity data in `F_{q^2}/F_q`.

The expected counts are the classical Hermitian unital parameters:

```text
null projective points          q^3 + 1
chosen positive projective poles q^2(q^2 - q + 1)
points on each pole-chain        q + 1
poles through each point         q^2
unique pole through P != Q       1
```

The reusable Lean assembly target is now:

```text
FiniteHermitianPositivePoleUnitalPackage
FiniteHermitianPositivePoleUnitalPackage.toUnitalModel
FiniteHermitianBoundaryChainUnitalPackage
FiniteHermitianBoundaryChainUnitalPackage.boundaryPointsOnChain_filter_card
FiniteHermitianBoundaryChainUnitalPackage.positivePolesThroughBoundaryPoint_filter_card
FiniteHermitianBoundaryChainUnitalPackage.commonPositivePolesThroughBoundaryPair_card
FiniteHermitianBoundaryChainUnitalPackage.toPositivePoleUnitalPackage
FiniteHermitianBoundaryChainUnitalPackage.toPositivePoleUnitalPackage_card_identity
finiteGF4HermitianBoundaryChainUnitalPackage
finiteGF4HermitianBoundaryChainUnitalPackage_card_identity
FiniteHermitianPositivePoleUnitalPackage.boundaryPointsOnPole
FiniteHermitianPositivePoleUnitalPackage.positivePolesThroughPoint
FiniteHermitianPositivePoleUnitalPackage.pole_contains_q_add_one_boundary_points
FiniteHermitianPositivePoleUnitalPackage.point_lies_on_q_squared_positive_poles
FiniteHermitianPositivePoleUnitalPackage.commonPolesThroughPair
FiniteHermitianPositivePoleUnitalPackage.pair_lies_on_unique_positive_pole_card
```

Thus the general `F_{q^2}` task should prove the five fields of this package
for the intrinsic incidence relation `h(z,p)=0`:

```text
boundary_card
positive_pole_card
pointsOnPole_card
polesThroughPoint_card
uniquePole_through_pair
```

The concrete order-two instance is checked as:

```text
finiteGF4HermitianOrthogonalityPositivePoleUnitalPackage
finiteGF4HermitianOrthogonalityPositivePoleUnitalPackage_unital_card_identity
```

The finite-facing layer also records the unital incidence shape attached to
the null boundary: finite boundary points, finite chains, standard unital
cardinalities, `q+1` points on each chain, `q^2` chains through each point, a
unique chain through every pair of distinct boundary points, and the matching
chain-side and point-side incidence counts.

## Boundary Analogue

Over `C`, the null boundary carries Heisenberg/CR contact geometry.  Over a
finite Hermitian field, the corresponding object is the Hermitian unital:

```text
P(V_0) over F_{q^2}.
```

The contact-volume residue slot should become a counting/incidence
normalization:

```text
standard contact volume
  -> standard unital incidence count

BoundaryContactResidue
  -> finite boundary incidence residue
```

This is not part of the first complex paper, but the first paper should state
that the algebraic core is involution-based and that CR/contact analysis is
the complex analytic specialization.

## Lean Interface Target

After the checked complex prototype, the first abstract layers are now:

```text
RawHermitianFormOver K V
ProjectiveHermitianFormOver K V
```

The raw layer assumes a starred commutative scalar ring and restates:

```text
pairNumerator_smul
pairDenominator_smul
gramDet2_smul
tripleProduct_smul
crossRatioNumerator_smul
crossRatioDenominator_smul
crossRatioScale_factors_eq
```

with `N(lambda)=lambda*star(lambda)` instead of `Complex.star`.

The projective layer assumes a starred scalar field with scalar-action laws and
`star` preserving nonzero scalars.  It defines projective equivalence,
projective points, non-null pair representatives, quotient-level
`projectivePairEta`, `projectiveQuadrance`, denominator-nonzero
`projectiveCrossRatio`, intrinsic null/anisotropic projective strata, and
chosen algebraic polarity strata.

This keeps the Wildberger-style finite-field promise alive without forcing the
current `CH2` manuscript to formalize finite Hermitian geometry immediately.

The next abstraction step is no longer the abstract strata or the incidence
shape themselves; it is to instantiate the chosen polarity split and the
finite unital model for concrete finite Hermitian fields.
