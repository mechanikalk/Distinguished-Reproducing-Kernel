# CP2 Calculus Development Plan

The CP2 project should be developed as a compact Hermitian projective calculus,
not as a CH2 manuscript with signs changed.  The base object is
\(\mathbb{CP}^2=\mathbb P(V)\) for a three-dimensional positive-definite
Hermitian vector space \(V\cong\mathbb C^3\).  Its symmetry group is
\(PU(3)\), and its analytic metric readout is the Fubini--Study metric.

## Core Principle

```text
positive Hermitian projective datum -> projective invariant -> compact metric readout
```

There are no negative, null, or positive strata over \(\mathbb C\).  Therefore
the CP2 calculus should not import the CH2 null boundary, Heisenberg chart,
spinal sphere boundary trace, or CR/contact atlas.  Those structures are
special to the noncompact signature \((2,1)\) model.  The CP2 replacements are:

- positive-definite Hermitian projective space;
- Fubini--Study distance and Kähler form;
- projective lines \(\mathbb{CP}^1\) as complex geodesics;
- unitary polarity between points and projective lines;
- pair modulus, determinant quadrance, and polar spread;
- triple-product phase, also known as the Bargmann or Pancharatnam phase;
- homogeneous line-bundle kernels and normalized coherent-state overlaps;
- finite Hermitian polarity geometry as an algebraic specialization, not as an
  analytic boundary.

## First Invariants

For nonzero \(z,w\in V\), define
\[
  \eta(z,w)
  =
  \frac{|h(z,w)|^2}{h(z,z)h(w,w)}.
\]
Over \(\mathbb C\) with \(h\) positive definite,
\[
  0\le \eta(z,w)\le 1.
\]
The compact projective quadrance is
\[
  q(z,w)=1-\eta(z,w)
  =
  \frac{h(z,z)h(w,w)-|h(z,w)|^2}{h(z,z)h(w,w)}.
\]
The Fubini--Study distance readout is
\[
  \cos^2 d_{FS}([z],[w])=\eta(z,w),
  \qquad
  \sin^2 d_{FS}([z],[w])=q(z,w).
\]

## Three-Point Phase

For three nonzero vectors,
\[
  T(z_1,z_2,z_3)
  =
  h(z_1,z_2)h(z_2,z_3)h(z_3,z_1).
\]
Its modulus is determined by the pair moduli:
\[
  |T|^2
  =
  |h(z_1,z_2)|^2|h(z_2,z_3)|^2|h(z_3,z_1)|^2.
\]
After projective normalization, its independent part is its phase.  For
unit-normalized vectors \(h(z_i,z_i)=1\), the Gram determinant identity is
\[
  \det(h(z_i,z_j))
  =
  1-\eta_{12}-\eta_{23}-\eta_{31}
  +T+\overline T.
\]
Since the Gram matrix is positive semidefinite, this gives the compact
three-point inequality
\[
  1-\eta_{12}-\eta_{23}-\eta_{31}
  +2\operatorname{Re}T
  \ge 0.
\]
This is the CP2 analogue of the Hermitian three-point phase constraint.

## Geodesic and Polarity Calculus

Complex geodesics in \(\mathbb{CP}^2\) are projective lines
\[
  \mathbb P(W)\cong\mathbb{CP}^1,
  \qquad \dim_{\mathbb C}W=2.
\]
Each line has a unique Hermitian pole:
\[
  p_L\in \mathbb P(W^\perp).
\]
This gives point-line incidence and distance formulas by pair invariants:
\[
  [z]\in L
  \quad\Longleftrightarrow\quad
  h(z,p_L)=0,
\]
and the point-line Fubini--Study spread is read from
\[
  \eta(z,p_L)
  =
  \frac{|h(z,p_L)|^2}{h(z,z)h(p_L,p_L)}.
\]

## Triangle Trigonometry Targets

The CP2 triangle calculus should include:

1. denominator-cleared pair and determinant quadrance identities;
2. compact Hermitian Pythagoras for orthogonal joins;
3. a CP2 Hermitian cross law relating three pair quadrances and triple phase;
4. polar spread laws for projective lines and their poles;
5. specializations to triangles contained in a \(\mathbb{CP}^1\);
6. real-locus reductions to ordinary spherical or elliptic trigonometry.

The key difference from CH2 is boundedness:
\[
  0\le q\le 1,
  \qquad
  0\le d_{FS}\le \frac{\pi}{2}.
\]

## Cross-Ratio and Line Calculus

Every projective line \(L\cong\mathbb{CP}^1\) carries the usual complex
projective cross-ratio.  The CP2 corpus should develop:

- cross-ratios of four points on a line;
- cross-ratios of four lines through a point;
- compatibility with Hermitian polarity;
- unitary covariance under \(PU(3)\);
- finite-field versions over \(\mathbb F_{q^2}\).

## Bisectors

For two focus points \(a,b\), the compact Hermitian bisector is the
denominator-cleared equal-overlap locus
\[
  |h(x,a)|^2h(b,b)-|h(x,b)|^2h(a,a)=0.
\]
Unlike CH2, this is not studied through a null boundary trace.  The CP2
calculus should instead analyze:

- projective descent of the bisector polynomial;
- normal forms under \(PU(3)\);
- the special orthogonal-focus case;
- intersections with projective lines;
- relation to Fubini--Study equidistance.

## Kernel Calculus

The compact kernel theory should use the hyperplane line bundle and its
powers.  For degree \(k\),
\[
  K_k(z,w)=h(z,w)^k
\]
is the homogeneous kernel before projective normalization.  The normalized
overlap is
\[
  \Phi_k([z],[w])
  =
  \frac{|h(z,w)|^k}{h(z,z)^{k/2}h(w,w)^{k/2}}
  =
  \eta(z,w)^{k/2}.
\]
In affine coordinates \(u\in\mathbb C^2\), the Fubini--Study potential is
\[
  \phi(u)=\log(1+\|u\|^2),
\]
and the local kernel base is
\[
  1+\langle u,v\rangle.
\]

## Finite Hermitian Specialization

Over \(\mathbb F_{q^2}\) with Frobenius involution, a nondegenerate Hermitian
form still defines a unitary polarity on \(\mathbb P^2(\mathbb F_{q^2})\).
The absolute points
\[
  h(z,z)=0
\]
form the Hermitian unital.  In the CP2 corpus this should be presented as a
finite algebraic specialization of unitary polarity, not as a boundary of the
complex analytic space.

Targets:

- count projective points and lines;
- count absolute and nonabsolute points;
- prove unital incidence numbers;
- translate pair invariants into norm fibers;
- compare with the compact complex formulas only at the algebraic level.

## Proposed Paper Order

1. Hermitian projective model of \(\mathbb{CP}^2\).
2. Pair modulus, determinant quadrance, and Fubini--Study recovery.
3. Projective lines, poles, and polar spread.
4. Triple-product phase and the compact Gram identity.
5. Triangle trigonometry in compact Hermitian form.
6. Cross-ratio calculus on lines and pencils.
7. Projective-unitary covariance under \(PU(3)\).
8. Bisectors and normal forms.
9. Compact kernel and coherent-overlap calculus.
10. Finite Hermitian polarity and unital incidence.
11. Polynomial identity catalogue.

## Manuscript-Only Development Gate

The CP2 corpus should be developed as written mathematics: roadmap notes,
derivations, theorem inventories, and a polished TeX manuscript.  No formal
code layer is part of this project.

Before the manuscript is treated as complete, it should pass the following
checks:

- every theorem stated in the paper has a proof or an explicit citation;
- every analytic readout is derived from a projective Hermitian invariant;
- no CH2-only null-boundary, Heisenberg, CR/contact, or spinal-sphere
  machinery appears as a CP2 construction;
- finite Hermitian material is presented as unitary polarity/incidence
  geometry, not as a complex analytic boundary;
- the bibliography distinguishes standard ingredients from the integrated
  CP2 calculus developed in the manuscript.
