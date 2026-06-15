# H_qq Shell-Core Crossover Working Note

Status: exploratory working note, not a manuscript.

Date started: 2026-05-24.

## Purpose

This note isolates the concrete derivative mechanism behind the core/shell
pattern observed in M16.  The target is the second configuration response
tensor

```text
H_qq = d^2 T_cell / d q d q.
```

The immediate goal is not to identify particles or compute QCD constants.  The
goal is to turn the observed core/shell behavior into a clean mathematical
object:

```text
radial closure weight -> Hessian eigenvalue split -> dimensionless shell threshold.
```

This is the first plausible constants-audit target because it produces a
dimensionless transition law from closure-response calculus rather than from an
inserted physical constant.

## M16 Prototype

M16 used a smooth radial inclusion weight

```text
W(q) = exp(-||q - c||^2 / rho^2).
```

The local closure density produced

```text
H_qq = (1/2) area_cell k_q psi^2 Hess(W).
```

When the scalar prefactor is positive, the signature and eigen-axis structure
of `H_qq` are exactly the signature and eigen-axis structure of `Hess(W)`.
Thus the core/shell pattern is already visible in the Hessian of the inclusion
weight.

## Radial Hessian Formula

Let

```text
r = q - c,
s = ||r||^2,
W(q) = F(s).
```

Then

```text
grad W = 2 F'(s) r,
Hess(W) = 4 F''(s) r r^T + 2 F'(s) I.
```

This immediately splits the response into radial and tangential eigendirections:

```text
lambda_rad(s) = 4 s F''(s) + 2 F'(s),
lambda_tan(s) = 2 F'(s).
```

The tangential eigenvalue has multiplicity `d - 1` in a `d`-dimensional local
configuration chart.  The radial eigenvalue has multiplicity one away from the
center.

The shell threshold is the radial sign-switch condition

```text
lambda_rad(s) = 0,
```

or equivalently

```text
2 s F''(s) + F'(s) = 0.
```

This is the general radial closure-response equation behind the M16 shell.
In the Navier-Stokes dominant-balance Lean interface this is represented by
`RadialClosureHessianEigenSplit`, `RadialClosureShellThreshold`, and
`radialClosureHessian_shell_condition`.

## Gaussian Specialization

For

```text
F(s) = exp(-s / rho^2),
```

we have

```text
F'(s)  = -F(s) / rho^2,
F''(s) =  F(s) / rho^4.
```

Therefore

```text
Hess(W) = W (4 r r^T / rho^4 - 2 I / rho^2).
```

The eigenvalues are

```text
lambda_rad = W (4 r^2 / rho^4 - 2 / rho^2),
lambda_tan = -2 W / rho^2.
```

The radial sign switch occurs at

```text
4 r^2 / rho^4 = 2 / rho^2
```

so

```text
r_shell / rho = 1 / sqrt(2).
```

This is the first concrete dimensionless shell threshold.

## Core/Shell Interpretation

For the Gaussian representative:

```text
core:        r/rho < 1/sqrt(2)
             radial and tangential eigenvalues are negative
             mostly isotropic contraction / bulk curvature

shell:       r/rho = 1/sqrt(2)
             radial eigenvalue crosses zero
             radial susceptibility changes character

outer zone:  r/rho > 1/sqrt(2)
             radial eigenvalue positive, tangential eigenvalues negative
             saddle-like radial-vs-orthogonal response
```

This is not a flow field.  It is a curvature/susceptibility tensor for the
closure density.  The shell appears where the second spatial response changes
signature and orientation.

## Directed Variant

The accelerating/directed prototype used

```text
W(q) = exp(-||q - c||^2 / rho^2 + beta <u, q - c> / rho).
```

Write

```text
E(q) = -||q - c||^2 / rho^2 + beta <u, q - c> / rho,
W(q) = exp(E(q)).
```

Then

```text
grad E = -2(q - c)/rho^2 + beta u/rho,
Hess(E) = -2 I / rho^2,
```

and

```text
Hess(W) = W (gradE gradE^T - 2 I / rho^2).
```

The positive rank-one term is now aligned with `gradE`, so the eigen-axis switch
is biased by the direction `u`.  In dimensionless variables

```text
y = (q - c) / rho,
```

the sign-switch condition becomes

```text
||-2 y + beta u|| = sqrt(2).
```

Equivalently,

```text
||y - (beta/2) u|| = 1 / sqrt(2).
```

So the directed representative shifts the shell center in the prescribed
direction and weights the response anisotropically through the exponential
factor.

## DRK Reading

The shell threshold should be read as a closure-response crossover:

```text
bulk-like response
-> radial/tangential split
-> interface-like saddle response.
```

This gives a possible DRK analogue of a generated carrier-interface or
admissibility scale.  A standard scale such as `Lambda_QCD` should not be
treated as a primitive constant here.  The DRK target is instead:

```text
dimensionless closure threshold + representation length/energy map
-> observed carrier-interface/admissibility scale.
```

For the Gaussian prototype, the dimensionless part is

```text
r_shell / rho = 1 / sqrt(2).
```

The physical energy scale appears only after a representation assigns a
closure-response length `rho` or its reciprocal energy image.

## Relation To Current Papers

| Ingredient | Current location | Role |
| --- | --- | --- |
| Exact closure and `CH^2` selection | `papers/no-free-parameters/claims.md` | Upstream geometry and normalization. |
| Rank-three carrier / rank-two local frame | `papers/finite-closure-symmetry-ch2/claims.md` | Sector structure for later `SU(3)`/`U(2)` readings. |
| Response hierarchy `q`, `u`, `A`, `Theta` | `papers/generalized-forces/claims.md` | Natural owner of `H_qq`. |
| Shell-core crossover | `papers/thermodynamics-across-scales/claims.md` | Likely exact `CH^2` scale-transition paper. |
| Constants audit | `docs/constants-audit-working-note.md` | Classifies this as a prototype dimensionless threshold, not a fundamental constant. |

## First Theorem Targets

### Target 1: radial Hessian decomposition

For any smooth radial weight `W(q)=F(||q-c||^2)`, prove the Hessian formula

```text
Hess(W) = 4 F'' r r^T + 2 F' I
```

and the radial/tangential eigenvalue decomposition.

### Target 2: Gaussian shell threshold

For the Gaussian weight

```text
W(q)=exp(-||q-c||^2/rho^2),
```

prove the eigenvalue switch

```text
r_shell/rho = 1/sqrt(2).
```

### Target 3: directed Gaussian switch locus

For the directed weight

```text
W(q)=exp(-||q-c||^2/rho^2 + beta <u,q-c>/rho),
```

prove the switch locus

```text
||-2y + beta u|| = sqrt(2),
y = (q-c)/rho.
```

### Target 4: closure-response interpretation

State a careful proposition:

```text
If the scalar prefactor in H_qq is positive, the core/shell/interface
classification of H_qq is inherited from Hess(W).
```

This keeps the math honest and avoids overclaiming material-boundary behavior.

## Caveats

1. M16 used a smooth Gaussian inclusion representative, not true material
   boundary terms.
2. The shell is derivative-supported and boundary-like, but not yet a material
   interface theorem.
3. The threshold `1/sqrt(2)` is prototype-level.  It is not being promoted to a
   universal physical constant.
4. The QCD analogy should remain a bridge conjecture until the rank-three
   carrier sector and exact `CH^2` crossover are connected to a response
   theorem.

## Running Notes

### 2026-05-24: first target selection

This is the best first constants-audit target because it is concrete,
computable, dimensionless, and already tied to the generalized-forces layer.
It should precede attempts to derive `alpha_EM`, masses, or named particle
sectors.

### 2026-05-24: relation to stable excitations

The stable-excitation notes supply the later mode taxonomy.  This note supplies
the shell/core response mechanism.  The natural bridge is:

```text
H_qq shell-core crossover
-> closure-response support structure
-> stable localized/transported mode taxonomy.
```

Do not collapse these steps.  The Hessian threshold is a response crossover,
not already a particle classification.

### 2026-05-25: open-question pass

The current answers to the H_qq questions are:

| Question | Current answer | Status |
| --- | --- | --- |
| Which object owns `H_qq`? | The owner is the second configuration response `H_qq = D_q D_q T_K`, or its cell-local representative.  It is not a first force field and not a flow. | working answer |
| Can the radial Hessian theorem be coordinate-free? | Yes.  The coordinate-free statement is a Riemannian Hessian identity for a radial closure weight.  The Euclidean formula is a local normal-coordinate specialization. | theorem target |
| Does exact `CH^2` give a non-Gaussian weight? | Yes at the current model-form level.  The closed-form ball profile gives `K_diag(rho)=(1-rho^2)^(-gamma)`, so the decaying overlap weight gives `W_gamma(rho)=(1-rho^2)^gamma`. | working answer; normalization still open |
| Does the rank-three carrier alter the threshold? | It does not alter a scalar radial threshold when the carrier weight is scalar times identity.  It can alter multiplicity, admissible representations, and center-neutral composite conditions. | working answer |
| What bridges this to QCD-like carrier admissibility? | The bridge should combine a carrier-sector response threshold with global center compatibility.  `H_qq` supplies shell/interface response; the rank-three carrier supplies `Z_3` center structure inside the global `Z_6` condition. | conjectural theorem path |

### 2026-05-25: terminology correction

Do not describe the `H_qq` bridge as an averaging or effective-description
procedure.  In DRK the object is not a loss of microscopic data.  The
mathematical object is an exact closure-response threshold:

```text
second response changes signature
-> shell/interface support becomes admissible
-> carrier-center compatibility selects allowed composite support.
```

Preferred language:

```text
closure-interface threshold,
carrier admissibility threshold,
shell/interface response,
center-neutral carrier support.
```

## Coordinate-Free Hessian Target

Let `(M,g)` be the realized branch or a local finite-frame representative, let
`c in M`, and let

```text
r(x) = dist(x,c).
```

For a radial closure weight

```text
W(x) = f(r(x)),
```

the coordinate-free Hessian identity is

```text
nabla^2 W = f''(r) dr tensor dr + f'(r) nabla^2 r.
```

Equivalently, for `s=r^2` and `W=F(s)`,

```text
nabla^2 W = F''(s) ds tensor ds + F'(s) nabla^2 s.
```

In Euclidean normal coordinates,

```text
ds = 2 r_flat,
nabla^2 s = 2 g,
```

so this reduces to

```text
Hess(W) = 4 F'' r_flat tensor r_flat + 2 F' g.
```

Thus the M16 formula is the flat local representative of a more general radial
closure-response Hessian theorem.

## Exact CH^2 Weight Target

The Gaussian representative was useful because it made the shell visible, but
the exact `CH^2` calculation should use the distinguished radial overlap coming
from the reproducing-kernel geometry.  The expected shape is not Gaussian.  In
the current Lean/formal interface, the closed-form diagonal ball profile is

```text
K_diag(rho) = (1 - rho^2)^(-gamma),
```

where `rho` is the ball radius and `gamma` is the Bergman power-law exponent.
For a decaying center-overlap or inclusion weight, use the inverse/normalized
decay profile

```text
W_gamma(rho) = (1 - rho^2)^gamma.
```

If the geodesic radial coordinate `R` is related to ball radius by

```text
rho = tanh(a R),
```

with `a` fixed by the curvature normalization, then

```text
W_gamma(R) = sech(a R)^p,
p = 2 gamma.
```

Thus the earlier schematic form is now tied to the existing closed-form
Bergman power-law interface.  The remaining normalization question is the value
of `a`, and whether the selected canonical exponent is fixed to the usual
complex-ball value or remains a stored power-law datum in the current formal
layer.

For

```text
f(R) = sech(a R)^p,
```

the radial second derivative satisfies

```text
f''(R) / f(R)
= p a^2 ((p + 1) tanh(a R)^2 - 1).
```

Therefore the radial sign switch occurs at

```text
tanh(a R_shell)^2 = 1 / (p + 1),
```

or

```text
R_shell = (1/a) artanh(1 / sqrt(p + 1)).
```

If the canonical exponent is `gamma = 3`, then `p = 6` and the dimensionless
radial condition is

```text
tanh(a R_shell)^2 = 1 / 7.
```

For such an exact radial weight, the shell equation is not automatically

```text
2sF'' + F' = 0.
```

That equation is the Euclidean `s=r^2` representative.  On `CH^2`, the exact
Hessian should be computed from

```text
nabla^2 W_CH2 = f'' dr tensor dr + f' nabla^2 r,
```

with the radial sign switch supplied by `f'' = 0`.  The Hopf and horizontal
tangential eigen-directions may have different magnitudes once the `CH^2`
Hessian of distance is inserted, but for a decaying profile with `f' < 0` and
positive geodesic-sphere shape eigenvalues, those tangential directions remain
contractive while the radial direction flips.

## Carrier Interface Target

The rank-three carrier should enter in three ways:

1. If the carrier response is scalar-radial, it inherits the same scalar shell
   threshold, with carrier multiplicity.
2. If the carrier representation contributes a nontrivial sector weight, it can
   shift the effective radial weight and therefore shift the threshold.
3. Independently of the local threshold, the carrier center constrains global
   admissibility.  Nontrivial carrier-center modes should be tested against the
   global `Z_6` compatibility condition.

The QCD-like bridge should therefore be:

```text
rank-three carrier response
+ H_qq shell/interface threshold
+ center/global compatibility
-> center-neutral composite or carrier-interface support.
```

This is a confinement-like admissibility program, not yet a confinement theorem.

## Remaining Open Questions

1. What is the exact curvature-normalized value of `a` in `rho=tanh(aR)`?
2. Is the selected canonical exponent fixed to `gamma=3` for `CH^2`, or should
   the current formal layer keep `gamma` as the stored Bergman power-law
   exponent?
3. What are the exact Hopf and horizontal tangential Hessian magnitudes for
   `W_gamma(R)` under the paper's `K_hol=-1` normalization?
4. Which carrier representations are globally admissible as isolated modes
   under the `Z_6` quotient?
5. Can a center-neutral carrier composite be shown to be the stable side of the
   `H_qq` shell/interface threshold?
