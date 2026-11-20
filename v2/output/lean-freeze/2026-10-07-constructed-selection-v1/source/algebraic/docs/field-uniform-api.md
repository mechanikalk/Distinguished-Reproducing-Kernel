# Field-Uniform Algebraic API

Status: C2.8 manuscript layer developed.

This note states the scalar hierarchy for the CH2 algebraic calculus.  The
purpose is to stop the manuscript from switching silently between analytic
complex hyperbolic language and finite/starred-field language.

## Layer A: Starred-Field Projective Algebra

Input:

```text
K                 field
star : K -> K     involution
V                 rank-three K-vector space
h : V x V -> K    Hermitian form
N(lambda)         lambda * star(lambda)
```

Projective rescaling is by nonzero scalars.  Every expression that is
homogeneous by a scalar norm descends to projective classes after either
division by the matching scalar weight or quotienting by norm scalars.

Native objects in this layer:

```text
Hermitian pairing h(z,w)
pair numerator h(z,w) h(w,z)
pair denominator h(z,z) h(w,w)
two-point Gram determinant
triple product -h(z1,z2)h(z2,z3)h(z3,z1)
cross-ratio numerator and denominator
norm-scalar phase quotient
```

This layer does not contain positivity, distance, CR forms, or analytic
arguments.  It is the denominator-cleared algebraic base.

Lean anchors:

```text
Stage1RawHermitianAlgebra.lean
Stage2ProjectiveQuotient.lean
Stage3InvolutivePhaseQuotient.lean
InvolutivePhaseQuotientData
```

## Layer B: Polarity-Stratified Algebra

Input:

```text
starred-field projective algebra
scale-stable null predicate
scale-stable nonisotropic/anistropic predicate
chosen positive-pole or polarity predicate when no order exists
```

Native objects in this layer:

```text
projective null points
projective anisotropic points
chosen positive-pole projective points
boundary-chain incidence h(x,p)=0
finite unital incidence packages
```

This layer is the correct replacement for negative/null/positive signs over
fields where no compatible order is available.  The word "positive" means a
chosen pole stratum, not an ordered inequality, unless the scalar field has an
ordered fixed field and the statement explicitly says so.

Lean anchors:

```text
NullProjectivePoint
PositiveProjectivePoint
InvolutiveProjectiveStrata
ChosenPolarityProjectiveStrata
FiniteHermitianUnitalModel
StandardFin3AnisotropicPolaritySourceData
```

## Layer C: Analytic Complex CH2

Input:

```text
K = C
h has signature (2,1)
V_- = {z : h(z,z) < 0}
V_0 = {z != 0 : h(z,z) = 0}
V_+ = {z : h(z,z) > 0}
```

Native objects in this layer:

```text
CH2 = P(V_-)
partial CH2 = P(V_0)
positive poles P(V_+)
complex geodesics and boundary chains
Cartan angular readout from triple product
Heisenberg boundary chart
CR/contact form and contact volume class
normalized ball kernel
```

Analytic functions such as absolute value, argument, differential forms, and
kernel asymptotics belong here.  They are readouts from the algebraic
expressions, not replacements for them.

Lean anchors:

```text
Stage4CH2BoundaryKernelCore.lean
standardSiegelHermitian
standardHeisenbergLift
standardHeisenbergContactVolumeDensityCandidate
NormalizedBallKernelCore
UniversalHermitianProjectiveCalculusCore
```

## Layer D: Finite Hermitian Specialization

Input:

```text
K'/K finite quadratic extension
star = Frobenius over K
N(x) = x * star(x)
standard Fin3 Hermitian form
standard null/anistropic polarity split
```

Native objects in this layer:

```text
finite null projective boundary
finite positive-pole chains
rank-two Hermitian unital incidence
norm-fiber row charts
support-chart representative normal forms
```

The finite layer is not a discretization of the analytic metric.  It is the
same Hermitian projective algebra interpreted over a finite field with
involution.

Lean anchors:

```text
finiteFieldQuadraticFrobeniusStar
finiteFieldQuadraticFrobeniusStar_norm
finiteFieldQuadraticFrobeniusStar_tracePairingNondegenerate
StandardFin3AnisotropicPolaritySourceData.ofFiniteFieldFrobeniusSupportChartDispatch
```

## Proposition: Layer Descent

Every invariant in Layer A is available in the analytic complex and finite
Hermitian layers after adding the relevant hypotheses.  Layer C adds ordered
sign strata and CR/contact analysis.  Layer D replaces ordered signs by
scale-stable null/anistropic polarity strata and finite norm-fiber incidence.

Proof sketch: the expressions in Layer A are polynomial or rational
Hermitian expressions with explicit scalar weights.  The analytic and finite
specializations only add structure: signature/order in Layer C and finite
Frobenius/norm data in Layer D.  Projective descent has already been checked
by the Stage 1--3 scale laws.

## Manuscript Theorem Layer

The manuscript now packages the API as:

```text
A. starred projective data: (K, star, V, h)
B. projective strata: scale-stable null, non-null, and pole predicates
C. analytic readouts: ordered signs, CR/contact forms, kernels, limits over C
D. finite readouts: Frobenius norm fibers and finite Hermitian incidence
```

The primitive scale-weight theorem records:

```text
P(z,w)=h(z,w)h(w,z)
D(z,w)=h(z,z)h(w,w)
Delta_H(z,w)=D(z,w)-P(z,w)

P(lambda z, mu w)
  = N(lambda)N(mu) P(z,w)
D(lambda z, mu w)
  = N(lambda)N(mu) D(z,w)
Delta_H(lambda z, mu w)
  = N(lambda)N(mu) Delta_H(z,w)
```

and

```text
T_H(lambda_i z_i)
  = N(lambda_1)N(lambda_2)N(lambda_3) T_H(z_1,z_2,z_3).
```

Cross-ratio numerator and denominator acquire the same endpoint factor, so
their quotient descends projectively.  These scale laws are the API reason
the later analytic and finite readouts are specializations rather than new
definitions.

Core status:

| ID | Statement | Status |
| --- | --- | --- |
| API.1 | The four algebraic/specialization layers are explicitly separated. | proved in manuscript |
| API.2 | Pair numerator, denominator, and Gram determinant have the same norm-scalar weight. | proved in manuscript |
| API.3 | Triple products descend modulo norm scalars. | proved in manuscript |
| API.4 | Cross-ratio numerator and denominator have matching endpoint weights. | proved in manuscript |
| API.5 | Analytic CH2 and finite Hermitian geometry are specializations of the starred-projective layer. | proved in manuscript |
