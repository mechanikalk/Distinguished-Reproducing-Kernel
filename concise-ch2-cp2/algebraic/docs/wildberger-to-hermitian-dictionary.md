# Wildberger-to-Hermitian Dictionary

This note translates the motivating features of Wildberger's universal
hyperbolic geometry into an independent Hermitian projective calculus for
`CH2`.

The point is not to claim that Wildberger's real theory already contains the
complex-hyperbolic theory.  The point is to preserve the algebraic strategy:
projective incidence first, null objects visible, measurements as rational
invariants, and trigonometric laws as polynomial identities after clearing
denominators.

## 1. Ambient Form

Wildberger real model:

```text
F^3 with B(x,y) = x1*y1 + x2*y2 - x3*y3.
```

Hermitian `CH2` model:

```text
C^3 with h(z,w) = z1*conj(w1) + z2*conj(w2) - z3*conj(w3).
```

Structural change:

```text
symmetric bilinear form
  -> Hermitian sesquilinear form
  -> phase and U(1) data become unavoidable.
```

## 2. Points

Wildberger:

```text
point = projective line [x:y:z].
```

Hermitian CH2:

```text
point = complex projective line [z] in P(V).
```

Complex-hyperbolic interior:

```text
interior point = [z] with h(z,z) < 0.
```

Boundary point:

```text
null point = [z] with h(z,z) = 0.
```

Positive/exterior point:

```text
positive point = [z] with h(z,z) > 0.
```

## 3. Lines and Dual Objects

Wildberger:

```text
line L = (l:m:n), with incidence lx + my - nz = 0.
dual point/line from the same coordinate triple.
```

Hermitian CH2:

```text
polar hyperplane p^perp = {[z] : h(z,p)=0}.
```

For `p in V_+`,

```text
C_p = P(p^perp cap V_-)
```

is a complex geodesic, and

```text
partial C_p = P(p^perp cap V_0)
```

is a boundary chain.

Important distinction:

```text
real line in RP^2
  -> complex projective hyperplane in CP^2
  -> complex geodesic / chain when the pole is positive.
```

## 4. Null Geometry

Wildberger:

```text
null point: B(x,x)=0
null line: B(l,l)=0
```

Hermitian CH2:

```text
null point: h(z,z)=0.
```

The boundary `P(V_0)` carries more structure than real null incidence:

```text
CR/contact geometry,
Heisenberg boundary model,
chains,
Cartan triple phase,
boundary cross ratios.
```

CH2-native boundary package:

```text
CR contact form or contact-volume class
Heisenberg boundary density
boundary chains from positive poles
```

Application-specific residue records can later be compared with this package,
but they are not part of the definition.

## 5. Perpendicularity

Wildberger:

```text
a perpendicular b <=> B(a,b)=0.
```

Hermitian CH2:

```text
[z] Hermitian-orthogonal to [w] <=> h(z,w)=0.
```

As in Wildberger's normalization, this gives quadrance value `1`:

```text
h(z,w)=0  ==>  q_H([z],[w])=1.
```

## 6. Quadrance

Wildberger:

```text
q(a,b) = 1 - B(a,b)^2 / (B(a,a)B(b,b)).
```

Hermitian replacement:

```text
eta_H([z],[w]) = |h(z,w)|^2 / (h(z,z)h(w,w)),
q_H([z],[w])   = 1 - eta_H([z],[w]).
```

Cleared determinant form:

```text
q_H([z],[w])
  = det [[h(z,z), h(z,w)], [h(w,z), h(w,w)]]
    / (h(z,z)h(w,w)).
```

Zero quadrance:

```text
q_H = 0
  <=> two-point Hermitian Gram determinant is zero
  <=> projective join has a null direction.
```

This is the direct analogue of Wildberger's zero-quadrance/null-line theorem.

## 7. Spread

Wildberger:

```text
spread between lines = dual quadrance between line coordinates.
```

Hermitian replacement:

```text
s_H(p^perp,q^perp)
  = 1 - |h(p,q)|^2/(h(p,p)h(q,q)).
```

For positive poles `p,q`, this is spread between complex geodesics/chains.

Important distinction:

```text
there is no single real-valued spread that captures all CH2 angular data.
```

The full Hermitian angular package also needs triple phase and boundary contact
data.

## 8. Cross Ratio

Wildberger uses cross-ratio logic to connect projective geometry and
quadrance/spread.

Hermitian replacement:

```text
X(a,b;c,d) = h(c,a)h(d,b)/(h(d,a)h(c,b)).
```

This is projectively invariant under independent rescalings.  On the boundary
it becomes the source of complex-hyperbolic boundary cross-ratio data.

## 9. Triple Laws

Wildberger has triple-quad and triple-spread polynomial laws.

Hermitian replacement starts with the three-point Gram determinant:

```text
det(h(z_i,z_j))
= h11 h22 h33
  - h11 |h23|^2
  - h22 |h13|^2
  - h33 |h12|^2
  + tau_H + conjugate(tau_H),
```

where

```text
tau_H = h12 h23 h31,
T_H = -tau_H.
```

Meaning:

```text
pair moduli alone do not determine a CH2 triangle.
the missing invariant is the triple-product phase.
```

This is the first polynomial trigonometric identity of the Hermitian calculus.

## 10. Null Trigonometry

Wildberger's null trigonometry studies special identities involving null points
and null lines.

Hermitian replacement:

```text
boundary null lines P(V_0),
chains from positive poles,
boundary cross ratios,
triple Cartan phase,
contact residue normalization.
```

The Hermitian null analogue is a contact/null boundary calculus:

```text
null incidence
+ boundary cross-ratio modulus
+ triple phase class
+ standard contact-volume residue
= BoundaryContactSpread.
```

## 11. Finite-Field Motivation

Wildberger's theory works over general fields of characteristic not two.

Hermitian replacement should later work over fields with involution:

```text
K/F with conjugation sigma,
h(z,w) = sum eps_i z_i sigma(w_i).
```

This suggests a finite Hermitian geometry analogue over `F_{q^2}/F_q`.
The first complex-paper pass should therefore avoid building definitions that
depend essentially on transcendental functions such as `arg`, `log`, `cosh`,
or `sinh`.

## 12. Application Translation

Wildberger measurement:

```text
quadrance/spread.
```

Independent Hermitian measurement package:

```text
pair modulus       eta_H, q_H, Delta_H
triple phase       T_H, conjugate(T_H), phase class
boundary contact   BoundaryContactSpread
finite incidence   Hermitian unitals over fields with involution
kernel data        normalized ball kernels and left-normalized ratios.
```

Downstream DRK/FPL terminology, when useful, should be read as an
interpretation of this package rather than as a source of definitions.
