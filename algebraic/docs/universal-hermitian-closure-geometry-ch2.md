# Universal Hermitian Projective Calculus For CH2

Definition spine for the first paper pass.

## 1. Hermitian Carrier

Let `V` be a rank-three complex vector space with nondegenerate Hermitian form
`h` of signature `(2,1)`.

```text
V_- = {z : h(z,z) < 0}
V_0 = {z != 0 : h(z,z) = 0}
V_+ = {z : h(z,z) > 0}
```

The complex hyperbolic plane and its boundary are:

```text
CH^2          = P(V_-)
partial CH^2 = P(V_0)
```

This is the base geometry.  No external branch-selection theorem is needed to
define it.

## 2. Projective Point Classes

For a nonzero vector `z in V`, write `[z]` for the projective line it spans.

Working classes:

- interior points: `[z]` with `h(z,z) < 0`;
- boundary/null points: `[z]` with `h(z,z) = 0`;
- exterior positive points: `[z]` with `h(z,z) > 0`.

The calculus keeps all three visible.  Negative lines are points of `CH^2`,
null lines are boundary points, and positive lines serve as polar data for
complex geodesics and boundary chains.

## 3. Hermitian Pair Invariant

For non-null projective points `[z]`, `[w]`, define:

```text
eta_H([z],[w]) = |h(z,w)|^2 / (h(z,z) h(w,w))
q_H([z],[w])   = 1 - eta_H([z],[w])
```

Scale invariance target:

```text
eta_H([lambda z],[mu w]) = eta_H([z],[w])
q_H([lambda z],[mu w])   = q_H([z],[w])
```

for nonzero `lambda`, `mu`.

Cleared determinant form:

```text
q_H([z],[w])
  = (h(z,z)h(w,w) - |h(z,w)|^2) / (h(z,z)h(w,w)).
```

This is the Hermitian replacement for a real-projective quadrance.  It is a
pair invariant on the non-null domain, not a boundary contact invariant.

## 4. Polar Spread

A positive line `[p]` defines:

```text
C_p      = P(p^perp cap V_-)
partial C_p = P(p^perp cap V_0)
```

where `C_p` is a complex geodesic and `partial C_p` is its boundary chain.
The spread between two such polar hyperplanes should be expressed by applying
the Hermitian pair/quadrance invariant to their positive polar vectors.

## 5. Hermitian Triple Product

For three nonisotropic projective points, define the algebraic triple product:

```text
T_H(z1,z2,z3)
  = -h(z1,z2) h(z2,z3) h(z3,z1).
```

Under representative rescaling, `T_H` changes by a norm scalar.  Therefore its
phase class is projectively meaningful.  Analytically, this recovers the
Cartan-angular-invariant type readout, but the algebraic primitive is the
triple product and its class modulo norm scalars.

## 6. Hermitian Cross Ratio

For projective quadruples on the nonzero-denominator domain, define:

```text
X(a,b;c,d) = h(c,a) h(d,b) / (h(d,a) h(c,b)).
```

The calculus should record:

- projective scale invariance;
- endpoint-swap inverse laws;
- simultaneous endpoint-pair preservation;
- ordered-pair conjugation;
- restrictions and degeneracy loci on the null boundary.

## 7. Boundary Contact Primitive

On `partial CH^2 = P(V_0)`, the boundary is a CR/contact manifold.  Over `C`,
it is modeled by the one-point compactification of the Heisenberg group.

The CH2-native boundary primitives are:

```text
projectivized null lift
finite Heisenberg pair kernel
boundary cross-ratio
boundary triple product
contact form theta
contact density theta wedge dtheta
boundary chains
```

This replaces any attempt to force a real-angle boundary spread onto the null
boundary.  Boundary quadrance is not the right object there.

## 8. Normalized Ball Kernel

In a normalized ball chart, introduce:

```text
B(z,w) = 1 - <z,w>
D(z)   = B(z,z)
K_gamma(z,w) = B(z,w)^(-gamma)
L_gamma(z,w) = K_gamma(z,w) / K_gamma(z,z)
```

The calculus should prove:

- Hermitian symmetry of the kernel;
- center normalization;
- diagonal nonvanishing on the ball;
- full pair-base nonvanishing on the open ball by Cauchy-Schwarz;
- left-normalized self value;
- factorization into pair modulus, radial normalization, and unit phase.

These are CH2 kernel facts.  Any later physical or reproducing-kernel
interpretation must instantiate these facts rather than define them.

## 9. First Theorem Targets

1. Pair invariant scale invariance.
2. Quadrance equals the two-point Gram determinant quotient.
3. Orthogonality gives quadrance value `1`.
4. Positive poles define complex geodesics and boundary chains.
5. Triple-product phase-class scale invariance.
6. Three-point Gram determinant expansion.
7. Cross-ratio scale invariance and swap/conjugation laws.
8. Heisenberg null-lift and finite pair-kernel formulas.
9. Contact-density formula in the finite Heisenberg chart.
10. Normalized ball kernel symmetry and left-normalized factorization.

## 10. Application Rule

If DRK/FPL or another external program suggests a useful target, the target
should first be rewritten in this language.  Examples:

```text
boundary residue       -> CR contact density / boundary-chain invariant
selected chart         -> projectivized null lift / Heisenberg compactification
selected kernel        -> normalized ball kernel formula
phase-contrast package -> left-normalized kernel factorization
response channel       -> optional invariant readout functor
```

Only after that translation is complete should one state an application theorem
for the external program.
