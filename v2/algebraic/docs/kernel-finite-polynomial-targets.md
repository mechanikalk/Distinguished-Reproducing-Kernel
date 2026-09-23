# Kernel, Finite-Theorem, Polynomial, And Manuscript Targets

Status: C2.6/C2.7/C2.10/C2.11 manuscript and Lean-facing layers developed;
C2.12 remains a target.

## Kernel Analytic Extension

The normalized ball kernel core is checked and the manuscript now develops the
kernel extension:

```text
K_gamma(z,w) = (1 - <z,w>)^(-gamma)
N_gamma(z,w) = K_gamma(z,w) / K_gamma(z,z)
```

For a ball automorphism with automorphy factor `J_g`,

```text
B(gz,gw) = B(z,w) / (J_g(z) conjugate(J_g(w))).
```

The left-normalized base

```text
A_L(z,w) = B(z,w) / D(z),    D(z)=B(z,z)
```

therefore satisfies

```text
A_L(gz,gw) = conjugate(J_g(z))/conjugate(J_g(w)) A_L(z,w).
```

The power kernel and normalized overlap transform as

```text
K_gamma(gz,gw)
  = (J_g(z) conjugate(J_g(w)))^gamma K_gamma(z,w),

N_gamma(gz,gw)
  = (conjugate(J_g(w))/conjugate(J_g(z)))^gamma N_gamma(z,w).
```

The phase/contrast split transforms by

```text
R_L(gz,gw) = |J_g(z)|/|J_g(w)| R_L(z,w),
U(gz,gw) = |J_g(z)| |J_g(w)|/(J_g(z) conjugate(J_g(w))) U(z,w).
```

For boundary points, the ball lift gives

```text
B(z,w) = -h_B(tilde z, tilde w).
```

If a Cayley map sends boundary lifts to Siegel lifts by

```text
C tilde_zeta = lambda_zeta xi_hat(p),
C tilde_eta  = lambda_eta  xi_hat(q),
```

then

```text
lim B(r zeta, s eta)
  = -lambda_zeta conjugate(lambda_eta) H(xi_hat(p), xi_hat(q)).
```

Thus the projectively normalized boundary limit is the Heisenberg pair kernel.

Core theorems:

| ID | Statement | Status |
| --- | --- | --- |
| KER.1 | Projective-unitary ball maps transform `K_gamma` by automorphy factors. | proved in manuscript |
| KER.2 | The left-normalized ratio cancels the left automorphy factor. | proved in manuscript |
| KER.3 | The unit phase/contrast split is compatible with covariance. | proved in manuscript |
| KER.4 | Boundary limits agree with the Heisenberg pair kernel where defined. | proved in manuscript |

## Finite Hermitian Standalone Theorem

The source route is checked, and the manuscript now gives the clean theorem:

```text
Theorem.
Let K'/K be a quadratic finite-field extension with |K| = q, equipped with
the Frobenius involution.  The projectivized null points and anisotropic
positive poles of the standard Hermitian form on (K')^3 form the finite
Hermitian unital of order q:

|boundary| = q^3 + 1
|chains| = q^2(q^2 - q + 1)
each chain has q + 1 boundary points
each boundary point lies on q^2 chains
two distinct boundary points determine a unique chain.
```

The manuscript proof uses the standard split Hermitian form, counts boundary
points by the trace/norm equation

```text
x + conjugate(x) + y conjugate(y) = 0,
```

counts anisotropic poles by subtracting the boundary from
`PG(2,q^2)`, and derives row, column, and unique-chain laws from Hermitian
polarity.

Core theorem status:

| ID | Statement | Status |
| --- | --- | --- |
| FIN.1 | The finite Hermitian boundary has `q^3 + 1` points. | proved in manuscript |
| FIN.2 | The anisotropic pole/chain-label set has `q^2(q^2-q+1)` points. | proved in manuscript |
| FIN.3 | Each chain contains `q+1` boundary points. | proved in manuscript |
| FIN.4 | Each boundary point lies on `q^2` chains. | proved in manuscript |
| FIN.5 | Two distinct boundary points determine a unique chain. | proved in manuscript |
| FIN.6 | The incidence structure is the finite Hermitian unital of order `q`. | proved in manuscript |

The Lean proof source is:

```text
StandardFin3AnisotropicPolaritySourceData.ofFiniteFieldFrobeniusSupportChartDispatch
```

## Polynomial Identity Catalogue

The manuscript now collects the denominator-cleared identity catalogue:

```text
two-point Gram determinant
three-point Gram determinant
triangle spread numerators Sigma_i = a_i D
cyclic Pythagoras Delta_ji Delta_ik = a_i D when s_i = 1
ideal triangle chain test T + conj(T) = 0
cross-ratio swap/inverse identities
chain incidence h(x,p)=0
chain tangency determinant Delta_H(p,q)=0
geodesic position determinant sign Delta_H(p,q)
unique-chain pole p = Span(xi,eta)^perp
chain cross-ratio endpoint identities
bisector equation
spinal sphere boundary equation
finite norm-fiber equations
```

Each identity should be stated before any analytic division, argument, or
absolute-value readout.

Core catalogue status:

| ID | Statement | Status |
| --- | --- | --- |
| POLY.1 | Two-point Gram determinant and denominator-cleared quadrance relation. | proved in manuscript |
| POLY.2 | Three-point Hermitian Gram determinant identity. | proved in manuscript |
| POLY.3 | Triangle constraint and phase-modulus relation. | proved in manuscript |
| POLY.4 | Cyclic spread numerator identities `Sigma_i = a_i D`. | proved in manuscript |
| POLY.5 | Hermitian Pythagoras specialization. | proved in manuscript |
| POLY.6 | Ideal boundary triangle chain test. | proved in manuscript |
| POLY.7 | Cross-ratio endpoint symmetries. | proved in manuscript |
| POLY.8 | Chain incidence, tangency, and unique-chain pole equations. | proved in manuscript |
| POLY.9 | Bisector and spinal-sphere equations. | proved in manuscript |
| POLY.10 | Kernel automorphy and left-normalized base covariance. | proved in manuscript |
| POLY.11 | Finite norm-fiber equations and incidence double count. | proved in manuscript |

## Formalization Expansion

Stage 9 now names each catalogue family explicitly.  The formalization layer
has also been expanded as follows:

```text
Stage 5: field-uniform API and domain routing structure
Stage 6: raw covariance preservation lemmas
Stage 7: triangle/chain theorem-family tags
Stage 8: bisector/spinal/contact-atlas theorem-family tags
Stage 9: kernel, finite, polynomial-catalogue, and formalization-expansion tags
```

The remaining work is low-level Lean proof completion for the theorem families
that are currently represented by checked tags and interfaces.

## Manuscript Restructuring

The final paper should separate:

```text
main theorem narrative
proof sketches
Lean/formalization appendix
finite-field appendix
application motivation appendix
```

This avoids letting implementation status text interrupt the geometry.

Lean-facing target:

```text
formalization/Stage9CH2KernelFinitePolynomialTarget.lean
```
