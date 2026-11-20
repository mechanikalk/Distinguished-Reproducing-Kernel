# Bisectors, Spinal Spheres, And CR Atlas Targets

Status: C2.3/C2.4 manuscript layers developed.

This note records the geometric objects beyond triangle and chain
trigonometry: bisectors, spinal spheres, and the full CR/contact atlas.

## Bisectors

For non-null focus points `[a]` and `[b]`, the algebraic bisector is the
projective zero locus of

```text
B_{a,b}(x)
  = h(x,a)h(a,x) h(b,b) - h(x,b)h(b,x) h(a,a).
```

On the non-null domain this is equivalent to the equal-kernel equation

```text
h(x,a)h(a,x) / h(a,a) = h(x,b)h(b,x) / h(b,b),
```

and, when `x` is also non-null, to equality of the two normalized pair
moduli `eta_H([x],[a]) = eta_H([x],[b])`.

The scaling law is

```text
B_{lambda a, mu b}(nu x) = |lambda mu nu|^2 B_{a,b}(x),
```

so the zero locus descends to projective classes.  The focus-swap law is

```text
B_{b,a}(x) = -B_{a,b}(x).
```

Projective-unitary maps preserve the polynomial exactly:

```text
B_{g a, g b}(g x) = B_{a,b}(x).
```

## Spinal Spheres

The boundary spinal sphere of the same pair is the null-boundary trace
satisfying the same denominator-cleared bisector equation.  Since `h(x,x)=0`,
this is a boundary/contact object, not a non-null quadrance object.

In the standard Siegel model

```text
H(Z,W)=Z0 conjugate(W2)+Z1 conjugate(W1)+Z2 conjugate(W0),
xi_hat(zeta,t)=((-|zeta|^2+i t)/2, zeta, 1),
xi_hat(infinity)=(1,0,0),
```

write `n_f = H(f,f)` and

```text
A_f(zeta,t)
  = H(xi_hat(zeta,t),f)
  = ((-|zeta|^2+i t)/2) conjugate(f2)
    + zeta conjugate(f1) + conjugate(f0).
```

Then the finite Heisenberg-chart spinal sphere equation is

```text
n_b A_a(zeta,t) conjugate(A_a(zeta,t))
  - n_a A_b(zeta,t) conjugate(A_b(zeta,t)) = 0.
```

The point at infinity lies on the spinal sphere iff

```text
n_b |a2|^2 - n_a |b2|^2 = 0.
```

## CR Atlas

Stage 4 checks the standard Heisenberg chart, affine similarities, dilations,
and standard inversion.  The manuscript now promotes these local calculations
to the full projective CR/contact atlas:

```text
projectivized null cone
-> finite Heisenberg chart plus infinity
-> chart overlaps from projective unitary maps
-> contact-form conformal law
-> chain-as-CR-circle compatibility
```

For every boundary point `omega`, choose a projective-unitary map `g_omega`
carrying `omega` to the standard infinity.  The chart

```text
psi_omega : boundary \ {omega} -> C x R
```

is defined by

```text
g_omega [xi] = [xi_hat(zeta,t)].
```

For an overlap transition `phi = psi_omega' o psi_omega^{-1}`, with
`G = g_omega' g_omega^{-1}`, the finite lifts satisfy

```text
xi_hat(phi(p)) = rho(p) G xi_hat(p)
```

for a nonzero scalar `rho(p)`.  Hence

```text
phi^* theta = |rho|^2 theta,
phi^*(theta wedge d theta) = |rho|^4 theta wedge d theta.
```

The boundary pair kernel has atlas covariance

```text
K(phi(p),phi(q)) = rho(p) conjugate(rho(q)) K(p,q).
```

Cross-ratios are therefore atlas invariant, while triple products are
multiplied by a positive norm factor, so their Cartan phase class is atlas
independent.

Chains are exactly the CR circles of this atlas.  In the chart `psi_omega`,
the chain of a positive pole `p` has finite equation

```text
H(xi_hat(zeta,t), g_omega p) = 0.
```

If `g_omega p = (p0,p1,p2)`, this is

```text
((-|zeta|^2+i t)/2) conjugate(p2)
  + zeta conjugate(p1) + conjugate(p0) = 0.
```

The omitted point `omega` lies on the chain iff `h(omega,p)=0`; in the
standard chart this is `p2=0`.

## Core Theorems

| ID | Statement | Status |
| --- | --- | --- |
| BIS.1 | The denominator-cleared bisector equation is projectively well-defined. | proved in manuscript |
| BIS.2 | Projective-unitary maps send bisectors to bisectors. | proved in manuscript |
| BIS.3 | The boundary trace of a bisector is the corresponding spinal sphere. | proved in manuscript |
| BIS.4 | Spinal spheres are expressed by boundary pair kernels in Heisenberg coordinates. | proved in manuscript |
| BIS.5 | The bisector equation is equivalent to equal normalized pair moduli on the non-null domain. | proved in manuscript |
| CR.1 | Heisenberg chart overlaps preserve the CR/contact distribution up to scale. | proved in manuscript |
| CR.2 | Chains are CR circles in the compactified boundary. | proved in manuscript |
| CR.3 | The standard inversion is one generator of the atlas transition calculus, not the whole atlas. | proved in manuscript |
| CR.4 | Boundary kernels, cross-ratios, and Cartan phase classes are compatible with atlas overlaps. | proved in manuscript |

Lean-facing target:

```text
formalization/Stage8CH2BisectorCRTarget.lean
```
