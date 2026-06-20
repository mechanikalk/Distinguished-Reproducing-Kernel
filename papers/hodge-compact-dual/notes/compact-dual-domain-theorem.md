# Compact-Dual Domain Theorem

Status: theorem-spine note for the Hodge compact-dual paper.

Purpose: develop the two readings of the compact-dual object independently,
then name the operation classes they force.  The conclusion is that the
`CP^2` reading is the algebraic domain and the `CH^2` reading is the calculus
domain.

## 1. Common Packet

### Definition 1.1. Hermitian projective packet

A Hermitian projective packet is a triple

```text
(V,h,[ - ]),
```

where `V` is a three-dimensional complex vector space, `h` is a Hermitian form
on `V`, and `[z]=Cz` denotes the projective class of a nonzero vector.

The compact-dual object is one Hermitian projective packet with two form-domain
readings:

```text
compact reading:     positive definite form, CP^2=P(V),
noncompact reading:  signature (2,1), CH^2=P(V_-).
```

The compact-dual change does not split the packet into two objects.  It changes
the form-domain reading of one projective Hermitian packet.

### Definition 1.2. Native operation

An operation on a reading is native if it is defined from the reading's domain
data and is covariant under the reading's native symmetry.

A chart may be used to compute a native operation, but the chart choice is not
itself native unless it is supplied as extra structure.

## 2. The Compact Reading: `CP^2`

### Definition 2.1. Compact reading

Assume `h` is positive definite:

```text
h(z,z)>0 for every nonzero z.
```

The compact reading is

```text
CP^2=P(V).
```

Equivalently,

```text
CP^2 = Proj C[Z0,Z1,Z2].
```

### Proposition 2.2. Every point is an ordinary projective point

In the compact reading, every nonzero vector defines an ordinary projective
point of `CP^2`; there is no sign stratification into negative, null, and
positive points.

**Proof.** Positive definiteness gives `h(z,z)>0` for every nonzero `z`.
Hence there are no nonzero vectors satisfying `h(z,z)=0` and no vectors of
negative norm.  Projectivizing all nonzero vectors gives one compact
projective carrier `P(V)`.

### Lemma 2.3. `CP^2` has no native null boundary

The compact reading has no intrinsic null boundary.

**Proof.** A null boundary would have to be defined by the equation
`h(z,z)=0`.  Positive definiteness makes this equation impossible for nonzero
vectors.  Therefore the projectivized null stratum is empty.

Equivalently, the projective-unitary group acts transitively on `CP^2`.
Without extra structure, no nonempty proper subset of points can be a native
boundary, because a native boundary would have to be preserved by the native
symmetry.  The whole space is not a boundary because it consists of ordinary
domain points, and the empty set cannot be approached.  Thus no intrinsic
boundary exists.

### Lemma 2.4. Chart-infinity is absorbed as projective incidence

Let `Z_0 != 0` be an affine chart in `CP^2`.  Its complement `Z_0=0` is not a
native boundary; it is an ordinary projective line.

**Proof.** The affine chart identifies a copy of `C^2` inside `CP^2`.  The
complement

```text
Z_0=0
```

is a projective line.  It is "infinity" only relative to the chosen chart.
The choice of chart is not determined by the positive Hermitian form, and a
projective-unitary change of homogeneous coordinates moves projective lines to
projective lines.  Therefore `Z_0=0` is chart-relative data, not native domain
data.

Since the complement consists of ordinary points of `CP^2`, it supports
projective incidence and intersection, not analytic boundary approach.

### Proposition 2.5. The compact reading closes finite homogeneous packets

Native compact expressions are homogeneous projective expressions with
matching weights.  The finite band spaces are graded pieces such as

```text
H^0(CP^2,O(k)).
```

**Proof.** Projective rescaling identifies `z` and `lambda z`.  Hermitian
expressions descend when numerator and denominator acquire the same norm-scalar
weight under this rescaling.  Thus pair moduli, Gram determinants, triple
products, cross-ratios, and homogeneous kernel packets are projective
expressions after quotienting or denominator clearing.

The sections of `O(k)` on projective space form finite-dimensional vector
spaces of homogeneous degree-`k` polynomials.  These spaces are compact
projective packets, not asymptotic boundary data.

### Theorem 2.6. The native compact operation class is finite projective

The compact reading closes the following native operation class:

```text
homogeneous projective identities,
projective incidence and intersection,
finite-dimensional graded bands,
compact Hermitian kernels,
cycle and divisor data,
finite Hermitian specializations.
```

**Proof.** Propositions 2.2 and 2.5 give the compact carrier and finite
homogeneous packets.  Lemmas 2.3 and 2.4 show that the compact reading has no
native admissible boundary: the null boundary is absent, and chart-infinity is
absorbed as projective incidence.  Therefore the native operations that close
on `CP^2` are compact projective operations.  Analytic quantities such as
Fubini-Study distance and local Kahler potentials may be read from these
projective expressions, but they are readouts rather than the primitive closed
operation class.

## 3. The Noncompact Reading: `CH^2`

### Definition 3.1. Noncompact reading

Assume `h` has signature `(2,1)`.  Define

```text
V_- = {z : h(z,z) < 0},
V_0 = {z != 0 : h(z,z) = 0},
V_+ = {z : h(z,z) > 0},
CH^2 = P(V_-),
partial CH^2 = P(V_0).
```

### Proposition 3.2. The noncompact reading has intrinsic strata

The sets `P(V_-)`, `P(V_0)`, and `P(V_+)` are intrinsic to the signature
`(2,1)` form.

**Proof.** Each stratum is defined by the sign of the same Hermitian form
`h(z,z)`.  Projective rescaling multiplies `h(z,z)` by the positive scalar
norm `lambda conjugate(lambda)`, so the sign is projectively well-defined.
The projective-unitary group preserves `h`, hence preserves the three strata.

### Theorem 3.3. `partial CH^2` is native boundary

The null stratum

```text
partial CH^2=P(V_0)
```

is a native boundary for the noncompact reading.

**Proof.** By Proposition 3.2, `P(V_0)` is intrinsic and preserved by the
native symmetry.  It is not made of interior points because the interior is
`P(V_-)`.

In the ball chart,

```text
CH^2 = {z in C^2 : ||z|| < 1},
partial CH^2 = {z in C^2 : ||z|| = 1}.
```

For a boundary point `zeta` with `||zeta||=1`, the curve `r zeta`, `0<r<1`,
lies in `CH^2` and approaches `zeta` as `r -> 1`.  Thus the boundary is
approachable from the domain.

### Proposition 3.4. The noncompact reading has non-removable limiting data

The native kernels, measures, and boundary contact readouts have non-removable
limiting behavior at `partial CH^2`.

**Proof.** The normalized ball kernel has the form

```text
K_gamma(z,w) = (1 - <z,w>)^(-gamma).
```

On the diagonal,

```text
K_gamma(z,z) = (1 - ||z||^2)^(-gamma),
```

which diverges as `||z|| -> 1`.  The Bergman measure has the same boundary
singularity type, and the boundary inherits CR/contact data from the null
Hermitian structure.  These limiting behaviors cannot be replaced by ordinary
interior point values.

### Theorem 3.5. The native noncompact operation class is global analytic

The noncompact reading closes the following native operation class:

```text
boundary approach,
kernel asymptotics,
Green operators,
normalizability and spectral decay,
CR/contact boundary data,
Hessian/Laplacian variation.
```

**Proof.** Theorem 3.3 gives an intrinsic approachable boundary, and
Proposition 3.4 gives non-removable limiting behavior there.  Therefore the
native operations on the noncompact reading include limits, asymptotics,
boundary contact data, and analytic kernel behavior.  These operations require
continuous variation and cannot be reduced to finite compact projective
incidence alone.

## 4. The Operation Classes Named

### Definition 4.1. Algebraic domain

An algebraic domain is a reading whose native closed operation class is finite,
homogeneous, projective, graded, and compatible with incidence, cycles, and
finite-dimensional bands.

### Definition 4.2. Calculus domain

A calculus domain is a reading whose native closed operation class contains
continuous variation, admissible boundary or noncompact-end behavior, kernels,
Green operators, asymptotic decay, normalizability, and boundary contact data.

### Theorem 4.3. `CP^2` is the algebraic domain

In the compact-dual object, the `CP^2` reading is the algebraic domain.

**Proof.** The native compact operation class was computed in Theorem 2.6.
It is finite, homogeneous, projective, graded, and incidence-compatible.  By
Definition 4.1, this is exactly an algebraic domain.

### Theorem 4.4. `CH^2` is the calculus domain

In the compact-dual object, the `CH^2` reading is the calculus domain.

**Proof.** The native noncompact operation class was computed in Theorem 3.5.
It contains intrinsic boundary approach, kernel asymptotics, Green operators,
normalizability, spectral decay, and boundary contact data.  By Definition
4.2, this is exactly a calculus domain.

## 5. Domain Incompatibility

### Theorem 5.1. `CP^2` cannot host the native `CH^2` calculus class

`CP^2` cannot carry the global `CH^2` calculus operation class as a native
operation class.

**Proof.** The global `CH^2` calculus class requires an intrinsic approachable
boundary with non-removable limiting kernel or measure behavior.  Theorem 2.6
shows that `CP^2` has no native boundary: its apparent infinities are
chart-relative projective hyperplanes, hence ordinary incidence loci.  Therefore
the `CH^2` calculus class does not close natively on `CP^2`.

This does not deny local differential calculus on `CP^2`; it denies that the
global boundary/asymptotic calculus of `CH^2` is native to the compact reading.

### Theorem 5.2. The divide is forced by the Hermitian form

The algebra/calculus divide is forced by form-domain incompatibility.

**Proof.** In the signature `(2,1)` reading, the equation

```text
h(z,z)=0
```

has nonzero solutions.  Its projectivization is an intrinsic null boundary,
which supports the noncompact analytic operation class.

In the positive-definite reading,

```text
h(z,z)>0 for every nonzero z.
```

The null boundary is absent.  Any attempted infinity must come from an affine
chart choice and is absorbed as projective incidence.  Thus the same Hermitian
projective packet has different native operation closures under the two
readings: the noncompact form gives calculus, and the compact form gives
algebra.

## 6. Compact-Dual Transfer

### Theorem 6.1. Compact-dual transfer preserves the invariant packet and
changes the operation class

The compact-dual transform preserves the Hermitian projective invariant packet
while changing the native operation class.

**Proof.** Pair invariants, Gram determinants, triple products, and
cross-ratios are defined by the projective Hermitian packet and its scaling
laws.  These expressions survive both readings.

What changes is the form-domain status of infinity.  In the noncompact
reading, the null locus is present and supports boundary calculus.  In the
compact reading, the null locus is absent and chart-infinity is absorbed as
projective incidence.  Thus the invariant packet is shared, but the operation
class changes:

```text
CH^2 reading: calculus of approach.
CP^2 reading: algebra of compact realization.
```

## 7. LCD Corollary

### Corollary 7.1. LCD domain authority

Assume LCD: the domain and its closed native operations determine the valid
form of a statement.  Then:

```text
CH^2 validates calculus statements:
  kernels, Hessians, Green operators, boundary limits, spectral decay.

CP^2 validates algebraic statements:
  homogeneous identities, finite bands, projective cycles, compact classes.
```

**Proof.** By Theorem 4.4, the native closed operation class on `CH^2` is
global calculus.  By Theorem 4.3, the native closed operation class on `CP^2`
is compact projective algebra.  LCD identifies admissible statements with the
operation class closed by the domain.  The conclusion follows.

## 8. Hodge Routing

### Corollary 8.1. Hodge routing

For the Hodge paper, the first section can use this theorem as follows.

1. State the compact-dual object as one Hermitian projective packet with two
   native operation domains.
2. Prove that the diagonal `(k,k)` condition is a compact-dual fixed-locus
   condition.
3. Use the domain theorem:

   ```text
   rational fixed packet      lives in the compact-dual invariant packet,
   algebraic realization      is a CP^2-domain statement,
   analytic decomposition     is a CH^2-domain statement.
   ```

4. The Hodge statement then becomes:

   ```text
   every rational fixed-locus packet has its CP^2 algebraic realization.
   ```

This does not narrow the Hodge conjecture to `CP^2`.  It identifies which side
of the compact-dual object supplies the algebraic operation class required for
cycle realization.

## 9. Source Anchors

The supporting manuscripts and notes are:

```text
/Users/socrates/projects/physics/fpl/algebraic/README.md
/Users/socrates/projects/physics/fpl/algebraic/claims.md
/Users/socrates/projects/physics/fpl/algebraic/docs/general-ch2-calculus-core.md
/Users/socrates/projects/physics/fpl/algebraic/docs/field-uniform-api.md
/Users/socrates/projects/physics/fpl/algebraic/docs/kernel-finite-polynomial-targets.md
/Users/socrates/projects/physics/fpl/algebraic/cp2/tex/main.tex
```

Compatibility point:

```text
CH^2 already has a denominator-cleared algebraic invariant base.
That does not make it the algebraic domain.
Its native closed operation class adds boundary, contact, kernel, asymptotic,
and spectral operations.

CP^2 has analytic readouts.
That does not make it the calculus domain.
Its native closed operation class is compact, homogeneous, finite-band,
projective algebra.
```
