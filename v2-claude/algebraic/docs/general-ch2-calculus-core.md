# General CH2 Calculus Core

This project should be read as a general algebraic calculus for complex
hyperbolic two-space.  The DRK/FPL corpus motivates the need for the calculus
and supplies one important application layer, but the mathematical construction
does not depend on DRK or FPL.

## Core Mathematical Object

The base object is a Hermitian vector space

```text
(V,h),    dim_C V = 3,    signature(h) = (2,1).
```

The complex hyperbolic plane and its boundary are:

```text
CH^2        = P(V_-)
partial CH^2 = P(V_0)
```

where:

```text
V_- = { z : h(z,z) < 0 }
V_0 = { z != 0 : h(z,z) = 0 }
V_+ = { z : h(z,z) > 0 }.
```

The calculus treats negative, null, and positive projective classes together:
negative lines are points of `CH^2`, null lines are boundary points, and
positive polar vectors represent complex geodesics and boundary chains.

## CH2-Native Invariants

The general calculus should develop these invariants before any DRK/FPL
interpretation is attached.

The core should not admit an external construction as such.  Only the
corresponding CH2-native object, independently defined and proved here, is
admissible.  For example, what an application calls a residue should become a
CR/contact density or boundary-chain statement; what it calls a preferred
kernel should become a ball-model kernel theorem; what it calls a labelled
direction should become an optional readout from pair, phase, cross-ratio, or
contact data.

1. Pair invariant:

```text
eta_H([z],[w]) = |h(z,w)|^2 / (h(z,z) h(w,w))
q_H([z],[w])   = 1 - eta_H([z],[w])
Delta_H(z,w)  = h(z,z)h(w,w) - |h(z,w)|^2
```

These are projective Hermitian invariants on non-null pairs.  The determinant
form `Delta_H` is the algebraic replacement for a real-hyperbolic quadrance
identity.

The additive Hermitian join interface, and the standard Siegel model, now have
a checked null-join witness:

```text
v(z,w) = h(z,z) w - h(w,z) z
h(v(z,w), v(z,w)) = h(z,z) Delta_H(z,w)
```

Thus Gram degeneracy gives a null vector candidate in the two-vector join.  In
the strengthened abstract join interface, nonzero pair denominator plus
vanishing witness forces projective equivalence; therefore projectively
distinct non-null pairs have a nonzero witness.  At the representative level,
zero quadrance now constructs a checked `NullJoinRepresentative`, and zero
quadrance plus projective distinctness constructs a checked projective
null-join point.

2. Triple invariant:

```text
T_H(z1,z2,z3) = -h(z1,z2) h(z2,z3) h(z3,z1)
```

The phase class of `T_H` is the algebraic origin of the Cartan angular
invariant.  The primitive is the triple product itself; `arg` is only an
analytic readout.

3. Cross-ratio invariant:

```text
X(a,b;c,d) = h(c,a)h(d,b) / (h(d,a)h(c,b))
```

This is a boundary and incidence invariant, with endpoint-swap inverse laws
and ordered-pair conjugation laws.

4. Boundary/contact invariant:

The null boundary `P(V_0)` carries a CR/contact structure.  In a standard
Heisenberg chart, the boundary formulas should identify:

```text
standard null lift
standard Hermitian finite pair kernel
boundary cross-ratio
boundary triple product
theta wedge dtheta contact density
compactified second-chart inversion
```

5. Compactified chart transitions:

The one-point compactified Heisenberg boundary should include overlap maps
between finite charts.  The standard inversion is a projective operation in
the Siegel model, and in finite Heisenberg coordinates it carries a pointwise
contact weight

```text
lambda(x,y,t) = 4 / ((x^2 + y^2)^2 + t^2).
```

The contact-volume law is therefore a CH2 boundary theorem, not an application
definition.

6. Normalized ball kernel:

In the normalized ball chart for `CH^2`, the Bergman/power-law kernel should
be stated as a CH2 theorem:

```text
K_gamma(z,w) = (1 - <z,w>)^(-gamma)
```

together with the left-normalized overlap, center normalization, diagonal
normalization, Hermitian symmetry, and pair-phase/contrast factorization.

7. Invariant readouts:

Application labels should be represented as maps out of the CH2 invariants
already defined above.  The core interface is:

```text
CH2InvariantReadoutCore
```

It records boundary pair, triple-product, cross-ratio, contact-density, and
kernel-ratio readouts.  This is deliberately one-way: the readout gives names
to CH2 objects but does not define them.

8. Finite Hermitian incidence:

Over fields with involution, the null boundary should be treated as a finite
Hermitian unital when the scalar field is finite.  The intrinsic incidence
data are boundary points, chains, positive-pole chain labels, cardinality
laws, the unique-chain-through-two-points property, and the incidence
double-count identity obtained by counting point-chain flags in either order.
The checked scalar/projective-form model now includes `F_4/F_2` with Frobenius
involution.  Its nonzero scalar group has checked cardinality `3`; its
Hermitian scalar norm is checked to be `0` exactly at zero and `1` on nonzero
scalars; the standard diagonal form is checked to vanish on the three
two-nonzero-coordinate support patterns and to equal `1` on one- and
three-coordinate support.  The support-pattern classification is checked in
both directions: nonzero isotropic means exactly two nonzero coordinates, and
anisotropic means odd support.  Its concrete representative counts are checked:
`27` nonzero isotropic representatives and `36` chosen-positive anisotropic
representatives.  Its
projective null stratum uses nonzero isotropic representatives, so the zero
vector is excluded before quotienting; and scalar rescaling is free on null and
chosen-positive representatives.  The concrete null-boundary and
chosen-positive-pole quotient types are finite.  A general finite projective
orbit-counting lemma is checked: when every projective fiber is a scalar
torsor, representative count equals projective-point count times scalar count.
The corresponding concrete `F_4` fibers are now identified with `F_4^×`, so
the order-two quotient counts are checked: `9` null-boundary points and `12`
positive poles.  These are also checked as the standard order-two unital
parameters `2^3+1` and `2^2(2^2-2+1)`, with the matching parameter
double-count identity.  The same order-two scalar model now also realizes the
signed norm-value equations over `ZMod 2`, giving a concrete signed
`F_4/F_2` norm-map witness whose support totals agree with these quotient
counts.  The signed witness is assembled from a scalar norm-fiber packet and a
base norm-value equation packet, which is the same modular route intended for
general `F_{q^2}/F_q`.  The order-two incidence scaffold is now instantiated
by transporting the affine plane of order three onto the checked `F_4`
quotient types.  The quotient-level Hermitian orthogonality incidence relation
is now defined and checked to be independent of projective representatives.
The transported incidence is now also expressed directly on the
chosen-positive pole quotient.  The representative-level Hermitian
orthogonality normal forms are checked for coordinate poles and full-support
poles.  Their support language has now been made projective: coordinate
zero-patterns are invariant under nonzero scalar rescaling, so null boundary
points carry quotient-safe two-coordinate support labels and positive poles
carry quotient-safe coordinate/full-support labels.  For coordinate positive
poles, the quotient-level incidence normal form is now checked: coordinate
`0`, `1`, and `2` poles are incident exactly with null support labels `12`,
`02`, and `01`.  The null support labels now also have quotient ratio charts:
each of `01`, `02`, and `12` is equivalent to the three-element nonzero
scalar group, so each support class has cardinality `3` and the three cases
exhaust the null boundary.  Consequently each coordinate positive-pole chain
has exactly `3` null projective points.  For full-support positive poles, the
quotient-level support slices are now exact: each such pole is incident with
exactly one null point in each support class `01`, `02`, and `12`, and each
filtered slice has cardinality `1`; hence every full-support positive-pole
chain also has exactly `3` null projective points.  Since these four
positive-pole cases exhaust the chosen-positive quotient, the intrinsic
Hermitian equation now has the checked chain-size law: every chosen-positive
projective pole is incident with exactly `3` null projective points.  The dual
row law is now checked directly as well: each null projective point is
incident with exactly `4` chosen-positive projective poles, obtained from
`12` raw orthogonal positive representatives modulo three nonzero scalar
rescalings.  The unique-chain law is checked directly as well: each pair of
distinct null projective points lies on exactly one positive-pole chain under
the intrinsic Hermitian equation.  The older transported compatibility
certificate is still useful as a comparison target, but it depends on a
noncanonical affine labelling and should not be treated as the definition of
Hermitian incidence.  This CH2-native package now gives the direct
positive-pole Hermitian unital model
`finiteGF4HermitianOrthogonalityPositivePoleUnitalModel` in order two before
the construction is generalized over `F_{q^2}`.

## Application Layer

DRK/FPL enters only after the CH2 calculus exists.

In that layer, a downstream FPL/DRK application may choose:

```text
one selected CH2 branch
one selected boundary/contact residue
one selected normalized-ball kernel package
one selected response hierarchy interpretation
```

The current Lean Stage 4--6 files are therefore best understood as an
application and formalization bridge:

```text
general CH2 calculus
-> selected CH2 branch in FPL/DRK
-> boundary/kernel/readout application certificates
-> downstream application data expressed as CH2 readouts
```

This is useful and should stay, but it should not be presented as the origin
of the CH2 geometry.

## Revised Completion Target

The paper-level completion target should be split into two claims.

First, a CH2-native theorem package:

```text
Hermitian projective/null model
pair/quadrance determinant identities
triple phase and Cartan readouts
cross-ratio identities
Heisenberg boundary/contact formulas
normalized ball kernel and overlap formulas
```

Second, an optional downstream application theorem:

```text
a chosen FPL/DRK branch realizes the CH2-native package through selected
boundary, kernel, and readout application certificates.
```

This split lets the main paper be geometry, while the DRK/FPL material becomes
motivation, examples, and a downstream instantiation theorem.
