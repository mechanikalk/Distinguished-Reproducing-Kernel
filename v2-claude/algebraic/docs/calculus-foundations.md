# Algebraic Calculus Foundations

This note records the first actual calculus layer for universal Hermitian
projective geometry on `CH2`.

## 1. Convention

The prose convention follows the projective complex-hyperbolic literature:

```text
h(lambda z, mu w) = lambda * conjugate(mu) * h(z,w).
```

Thus `h` is linear in the first argument and conjugate-linear in the second.
The current Lean coordinate prototype uses the opposite orientation,

```lean
complexCoordinateHermitian n z w = sum_i star (z i) * w i
```

which is conjugate-linear in the first argument and linear in the second.  The
pair modulus and determinant identities are unchanged by this convention
switch.  The triple product is conjugated if the orientation is reversed, so
Lean statements should either fix the Lean convention explicitly or work with a
phase class modulo conjugation/orientation.

## 2. Hermitian Projective Carrier

Let `V` be a rank-three vector space over `C` with nondegenerate Hermitian form
`h` of signature `(2,1)`.

```text
V_- = {z : h(z,z) < 0}
V_0 = {z != 0 : h(z,z) = 0}
V_+ = {z : h(z,z) > 0}
```

The projective strata are

```text
H_- = P(V_-),     H_0 = P(V_0),     H_+ = P(V_+).
```

The standard complex-hyperbolic identification is

```text
CH^2 = H_-,      partial CH^2 = H_0.
```

The calculus keeps `H_+` visible because complex geodesics and polar data are
most naturally represented by positive vectors.

## 3. Pair Invariant and Hermitian Quadrance

For non-null projective points `Z=[z]`, `W=[w]`, define the signed Hermitian
pair modulus

```text
eta_H(Z,W) = |h(z,w)|^2 / (h(z,z) h(w,w)).
```

Define the Hermitian quadrance

```text
q_H(Z,W) = 1 - eta_H(Z,W).
```

This is the direct Hermitian analogue of Wildberger's quadrance formula.
The cleared form is the two-by-two Hermitian Gram determinant:

```text
Delta_H(z,w)
  = h(z,z) h(w,w) - |h(z,w)|^2,

q_H([z],[w])
  = Delta_H(z,w) / (h(z,z) h(w,w)).
```

The checked raw and quotient APIs now include the complement laws:

```text
quadrance_eq_one_sub_pairEta
pairEta_add_quadrance_eq_one
projectivePairSwap
projectivePairEta_swap
projectiveQuadrance_swap
projectivePairGramDegenerate
projectiveQuadrance_eq_one_sub_projectivePairEta
projectivePairEta_add_projectiveQuadrance_eq_one
projectiveQuadrance_eq_zero_iff_pairGramDegenerate
projectivePairGramDegenerate_swap
```

First identities:

```text
eta_H([lambda z],[mu w]) = eta_H([z],[w]),
q_H([lambda z],[mu w]) = q_H([z],[w]).
```

```text
q_H(Z,W) = q_H(W,Z).
```

```text
h(z,w) = 0  ==>  q_H([z],[w]) = 1.
```

```text
q_H([z],[w]) = 0  <=>  Delta_H(z,w) = 0
```

for non-null representatives.  The quotient layer names this condition as
`projectivePairGramDegenerate` and proves
`projectiveQuadrance_eq_zero_iff_pairGramDegenerate`, with
`projectivePairGramDegenerate_swap` recording symmetry under pair exchange.
Geometrically, `Delta_H(z,w)=0` says the projective line spanned by `z,w` is
Hermitian-degenerate, hence has a null direction.  This is the CH2 analogue of
Wildberger's zero-quadrance/null-join law.

Interior CH2 readout:

For `Z,W in CH^2`, both diagonal terms are negative and

```text
eta_H(Z,W) >= 1,
q_H(Z,W) <= 0.
```

The usual complex-hyperbolic distance readout is obtained analytically from
`eta_H`; the algebraic calculus keeps `eta_H` and `q_H` primary.

## 4. Projective Quotient Layer

Stage 1 works with representatives.  Stage 2 adds the quotient infrastructure.
The checked prototype introduces a carrier with scalar-action laws:

```text
ProjectiveHermitianForm
```

and the equivalence relation:

```text
z ~ w  <=>  exists lambda, scalarWeight(lambda) != 0
                    and w = lambda * z.
```

Checked Lean names:

```text
ProjectivelyEquivalent
projectivelyEquivalent_refl
projectivelyEquivalent_symm
projectivelyEquivalent_trans
projectiveSetoid
ProjectivePoint
```

The same file defines scale-stable projective strata:

```text
NullProjectivePoint
NegativeProjectivePoint
PositiveProjectivePoint
```

using stable predicates for:

```text
h(z,z)=0,
Re h(z,z)<0,
0<Re h(z,z).
```

The pair invariant, Hermitian quadrance, triple-product phase class, and cross
ratio now have checked quotient-level readouts:

```text
NonNullPairPoint
projectivePairEta
projectiveQuadrance
projectivePairGramDegenerate
projectivePairSwap
projectivePairSwap_involutive
TriplePoint
projectiveTriplePhase
projectiveTripleNormPhase
CrossRatioPoint
projectiveCrossRatio
projectiveCrossRatioPairSwap
projectiveCrossRatioPairSwap_involutive
projectiveCrossRatioDoubleSwap
projectiveCrossRatioDoubleSwap_involutive
projectiveCrossRatioPairSwap_doubleSwap_commute
NonzeroCrossRatioPoint
projectiveNonzeroCrossRatio
projectiveNonzeroCrossRatioSwapCD
projectiveNonzeroCrossRatioSwapAB
projectiveNonzeroCrossRatioSwapCD_involutive
projectiveNonzeroCrossRatioSwapAB_involutive
projectiveNonzeroCrossRatioSwapAB_swapCD_commute
projectiveNonzeroCrossRatio_swapAB_swapCD_eq
```

The norm-scalar readout quotients by factors of the form

```text
N(lambda)=lambda conjugate(lambda),
```

so it is the algebraic replacement for `C^*/R_{>0}`.  The remaining
quotient-layer abstraction is checked as `InvolutivePhaseQuotientData`, which
isolates the norm-scalar action laws needed by a general field with
involution.

## 5. Polar Hyperplanes and Hermitian Spread

A non-null vector `p in V` defines a projective hyperplane

```text
p^perp = {[z] : h(z,p)=0}.
```

For `p in V_+`, the slice

```text
C_p = P(p^perp cap V_-)
```

is a complex geodesic in `CH^2`, and

```text
partial C_p = P(p^perp cap V_0)
```

is its boundary chain.

The quotient prototype now records these as actual quotient-level objects:

```text
PositivePoleGeodesicRepresentative
PositivePoleGeodesicPoint
PositivePoleBoundaryChainRepresentative
PositivePoleBoundaryChainPoint
```

The rescaling lemmas prove that polar incidence is stable under independent
projective rescaling of the positive pole and the negative/null point.

For non-null polar vectors `p,q`, define the Hermitian spread between polar
hyperplanes by the same determinant expression:

```text
s_H(p^perp,q^perp)
  = 1 - |h(p,q)|^2 / (h(p,p) h(q,q)).
```

This is point-line duality in Hermitian form.  For positive polar vectors it is
the natural algebraic spread of complex geodesics/chains.  The zero-spread
condition is again the degeneracy of the two-pole Gram matrix.

## 6. Triple Product and Angular Invariant

For three projective points with representatives `z1,z2,z3`, define

```text
tau_H(z1,z2,z3)
  = h(z1,z2) h(z2,z3) h(z3,z1),

T_H(z1,z2,z3)
  = -tau_H(z1,z2,z3).
```

Under rescaling,

```text
T_H(lambda1 z1, lambda2 z2, lambda3 z3)
  = |lambda1 lambda2 lambda3|^2 T_H(z1,z2,z3).
```

Therefore the phase class of `T_H` is projectively invariant.  Over `C`, the
analytic readout

```text
A_H(z1,z2,z3) = arg T_H(z1,z2,z3)
```

is the Cartan-angular-invariant type datum.
Cyclic order is part of the algebra: cyclic permutation preserves `T_H`, while
reversing the cyclic orientation conjugates it.  Lean now records the raw
identity, the quotient-level cycle action, and quotient-level orientation
reversal through conjugation maps on both phase quotients:

```text
tripleProduct_cyclic
tripleProduct_reverse_eq_star
phaseClassStar
normPhaseClassStar
projectiveTripleCycle
projectiveTripleReverse
projectiveTriplePhase_cycle
projectiveTripleNormPhase_cycle
projectiveTriplePhase_reverse
projectiveTripleNormPhase_reverse
phaseClassStar_involutive
normPhaseClassStar_involutive
projectiveTripleCycle_order_three
projectiveTripleReverse_involutive
projectiveTripleReverse_cycle_eq_cycle_cycle_reverse
projectiveTripleCycle_reverse_cycle_eq_reverse
projectiveTripleReverse_cycle_reverse_eq_cycle_cycle
```

The algebraic primitive is not `arg`; it is the pair

```text
(T_H, conjugate(T_H))
```

together with the norm identity

```text
T_H * conjugate(T_H)
  = |h(z1,z2)|^2 |h(z2,z3)|^2 |h(z3,z1)|^2.
```

This is the finite-field-friendly replacement for a transcendental phase
function.

## 7. Three-Point Gram Identity

Let

```text
G_ij = h(z_i,z_j)
```

and let

```text
D_3(z1,z2,z3) = det(G).
```

Since `G` is Hermitian,

```text
D_3
= h11 h22 h33
  - h11 |h23|^2
  - h22 |h13|^2
  - h33 |h12|^2
  + tau_H + conjugate(tau_H).
```

In terms of `eta_ij = eta_H([z_i],[z_j])`,

```text
D_3
= h11 h22 h33 * (1 - eta_12 - eta_23 - eta_31)
  + tau_H + conjugate(tau_H).
```

Equivalently, using `T_H=-tau_H`,

```text
D_3
= h11 h22 h33 * (1 - eta_12 - eta_23 - eta_31)
  - T_H - conjugate(T_H).
```

This is the first polynomial trigonometric identity of the calculus.  It is
the Hermitian replacement for a real triple-quadrance law: pair moduli alone
do not determine the three-point configuration; the missing datum is the
triple-product phase.

## 8. Cross Ratio

For four projective points represented by non-null vectors where the
denominators are nonzero, define the Hermitian projective cross ratio

```text
X(a,b;c,d)
  = h(c,a) h(d,b) / (h(d,a) h(c,b)).
```

This is invariant under independent projective rescalings of `a,b,c,d`.
Its modulus and phase give the natural four-point extension of the pair and
triple invariants.  Boundary versions of this object are the algebraic source
for Koranyi-Reimann-style cross-ratio data.

Swapping either ordered pair exchanges numerator and denominator:

```text
crossRatioNumerator(a,b,d,c) = crossRatioDenominator(a,b,c,d),
crossRatioDenominator(a,b,d,c) = crossRatioNumerator(a,b,c,d),
crossRatioNumerator(b,a,c,d) = crossRatioDenominator(a,b,c,d),
crossRatioDenominator(b,a,c,d) = crossRatioNumerator(a,b,c,d).
```

Thus on the subdomain where both the numerator and denominator are nonzero,

```text
X(a,b;c,d) X(a,b;d,c) = 1,
X(a,b;c,d) X(b,a;c,d) = 1.
```

Lean checks this as `crossRatio_mul_swap_cd_eq_one`, at the representative
level as `CrossRatioRepresentative.value_mul_swapCD_eq_one`, and on the refined
projective nonzero domain as
`projectiveNonzeroCrossRatio_mul_swapCD_eq_one`.  The first-pair version is
checked by `crossRatio_mul_swap_ab_eq_one` and
`projectiveNonzeroCrossRatio_mul_swapAB_eq_one`.

Swapping both endpoint pairs preserves the cross-ratio value:

```text
X(b,a;d,c) = X(a,b;c,d).
```

Lean checks this as `crossRatio_swap_ab_cd` and at quotient level as
`projectiveCrossRatio_doubleSwap_eq`.  On the refined nonzero domain the
combined first-pair/last-pair endpoint swap preserves the quotient-level
cross-ratio value as `projectiveNonzeroCrossRatio_swapAB_swapCD_eq`.

Exchanging the two ordered endpoint pairs is the Hermitian phase symmetry:

```text
X(c,d;a,b) = conjugate(X(a,b;c,d)).
```

Lean checks the numerator and denominator versions as
`crossRatioNumerator_pair_swap_eq_star` and
`crossRatioDenominator_pair_swap_eq_star`, and the quotient-level form as
`projectiveCrossRatio_pairSwap_eq_star`.

These projective symmetry maps are genuine involutions on their stated
domains: `projectiveCrossRatioPairSwap_involutive` and
`projectiveCrossRatioDoubleSwap_involutive` for denominator-nonzero
quadruples, and `projectiveNonzeroCrossRatioSwapCD_involutive` and
`projectiveNonzeroCrossRatioSwapAB_involutive` for the refined
nonzero-numerator/denominator domain.  The two-point pair swap is likewise
checked as `projectivePairSwap_involutive`.

The symmetry calculus also records commutation laws: quotient-level ordered
pair exchange commutes with simultaneous endpoint-pair swap as
`projectiveCrossRatioPairSwap_doubleSwap_commute`, and the refined first-pair
and last-pair endpoint swaps commute as
`projectiveNonzeroCrossRatioSwapAB_swapCD_commute`.

## 9. Boundary Contact Primitive

Boundary points are null lines `[xi] in P(V_0)`.  Pair quadrance is undefined
on null pairs because the diagonal denominators vanish.  The boundary calculus
therefore starts with different primitives:

```text
null incidence:          h(xi,eta)=0 or not,
boundary cross ratio:    X(xi1,xi2;xi3,xi4),
triple phase:            arg(-h(xi1,xi2)h(xi2,xi3)h(xi3,xi1)),
contact residue:         standard CR/contact volume class.
```

The CH2-native exact-contact ingredient should be developed as:

```text
CR contact form or contact-volume class
Heisenberg density normalization
positive-pole boundary chains
```

Application records may later be compared with this package, but the boundary
contact primitive itself is defined inside CH2 geometry.  In a foundations
document, the remaining task is not to name an external carrier; it is to
complete the intrinsic atlas:

```text
P(V_0)             -> compactified Heisenberg boundary,
finite chart       -> theta = dt + 2(x dy - y dx),
chart transitions  -> CR/contact-conformal overlap laws,
positive poles     -> boundary chains.
```

Once that atlas exists, an application can only be a functorial comparison from
its preferred carrier back to these CH2 objects.

The boundary contact spread suggested by the CH2 geometry is therefore not a
single angle.  It is the package:

```text
BoundaryContactSpread
  = null incidence
  + boundary cross-ratio modulus
  + triple-product phase class
  + standard contact-residue normalization.
```

## 10. Intrinsic Readout Interfaces

After the CH2 invariants have been defined independently, the calculus may
package them into readout interfaces that remain internal to complex hyperbolic
geometry:

```text
pair modulus          -> two-point radial/Gram readout,
determinant quadrance -> null-join and projective-degeneracy readout,
polar spread          -> positive-pole/chains readout,
triple product        -> Cartan phase-class readout,
cross ratio           -> ordered boundary quadruple readout,
contact density       -> CR volume-class readout,
normalized kernel     -> ball-model overlap and phase/contrast readout.
```

The important point is that a readout is only a repackaging of already-defined
Hermitian data.  It may select coordinates, normalize a representative, or take
an analytic value such as an argument or modulus, but it cannot add a new
hypothesis from outside CH2.

A useful intrinsic package is therefore:

```text
CH2InvariantReadout
  = projective pair invariant
  + null-join witness
  + positive-pole chain data
  + triple phase class
  + cross-ratio value
  + contact-volume density
  + normalized kernel factorization.
```

External programs may later map their terminology into this package, but the
foundations paper should first prove the projective, Hermitian, contact, and
kernel identities listed here.

## 11. Finite Hermitian Roadmap

The algebraic core should later be stated over a field with involution.  Replace
complex conjugation by `bar`, and replace positive real scale factors by norm
scalars

```text
N(lambda)=lambda bar(lambda).
```

Then:

```text
eta_H = h(z,w)h(w,z)/(h(z,z)h(w,w))
T_H(lambda_i z_i) = N(lambda_1)N(lambda_2)N(lambda_3)T_H(z_i).
```

The phase class becomes a quotient by norm scalars, not `arg`.  Over `C` this
recovers `C^*/R_{>0}`; over `F_{q^2}/F_q` it becomes a finite Hermitian phase
class.  See `docs/finite-hermitian-involution-roadmap.md`.

## 12. Lean First Pass

The Lean layer should begin with algebra, not full CH2 analysis.

Minimal theorem targets:

```text
pair_eta_smul
pair_q_smul
pair_q_eq_gramDet_div
pair_q_eq_one_of_orthogonal
pair_q_eq_zero_iff_gramDet_eq_zero
projectiveQuadrance_eq_zero_iff_pairGramDegenerate
projectivePairGramDegenerate_swap
tripleProduct_smul
tripleProduct_cyclic
tripleProduct_reverse_eq_star
projectiveTriplePhase_reverse
projectiveTripleNormPhase_reverse
projectiveTripleCycle_order_three
projectiveTripleReverse_involutive
projectiveTripleReverse_cycle_eq_cycle_cycle_reverse
tripleProduct_normSq
threePoint_gramDet_identity
crossRatio_smul
crossRatio_mul_swap_cd_eq_one
crossRatio_mul_swap_ab_eq_one
crossRatio_swap_ab_cd
crossRatio_pair_swap_eq_star
```

Only after these identities are stable should downstream application files
compare their branch-selection or boundary-contact carriers with the intrinsic
CH2 package.
