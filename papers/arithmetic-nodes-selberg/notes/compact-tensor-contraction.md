# Exact adjoint contraction for compact weights 1 + 2 = 3

This construction retains all 18 complex tensor coordinates as 10 reproduced
coordinates and 8 complementary coordinates. It proves the stated
reconstruction, gives every complementary basis vector explicitly, and fixes
an orientation for which the full coordinate map has determinant one. It is a
finite-dimensional kernel identity; it does not assert a zeta resolvent identity.

## 1. The actual spaces and multiplication coefficients

Let \(\mathcal H_k\) be the space of homogeneous degree-\(k\) polynomials in
\(Z=(Z_1,Z_2,Z_3)\), with orthonormal basis

\[
 e_\alpha^{(k)}(Z)=\sqrt{\frac{k!}{\alpha!}}Z^\alpha,
 \qquad |\alpha|=k.
\]

Its kernel is
\(K_k(Z,W)=(Z\cdot\overline W)^k\). The compact affine-chart convention is
obtained by taking \(Z=(1,z_1,z_2)\), giving
\((1+z\cdot\overline w)^k\). In either convention,
\(K_1K_2=K_3\), and

\[
\dim_\mathbb C\mathcal H_1=3,\quad
\dim_\mathbb C\mathcal H_2=6,\quad
\dim_\mathbb C\mathcal H_3=10.
\]

Define \(M:\mathcal H_1\otimes\mathcal H_2\to\mathcal H_3\) by
\(M(f\otimes g)=fg\), extended linearly. Equivalently,
\((M\Psi)(Z)=\Psi(Z,Z)\). Write

\[
u_{i,\gamma}
 =e_i^{(1)}\otimes e_{\gamma-e_i}^{(2)},
 \qquad \gamma_i>0,\quad |\gamma|=3.
\]

These vectors form an orthonormal tensor basis, grouped by total multi-index
\(\gamma\). Direct comparison of the normalized monomials gives

\[
 M u_{i,\gamma}=\sqrt{\frac{\gamma_i}{3}}e_\gamma^{(3)},
 \qquad
 \Delta e_\gamma^{(3)}:=M^*e_\gamma^{(3)}
   =\sum_{i:\gamma_i>0}\sqrt{\frac{\gamma_i}{3}}u_{i,\gamma}.
\]

Different \(\gamma\)-groups are orthogonal and
\(\sum_i\gamma_i/3=1\). Thus

\[
\boxed{M\Delta=I_{10},\quad \Delta^*\Delta=I_{10},\quad
       M=\Delta^*,\quad\|M\|=\|\Delta\|=1.}
\]

In particular \(M\) is a coisometry, and \(\Delta\) is its isometric
adjoint. Applying the adjoint relation to evaluation sections also gives
\(\Delta k_x^{(3)}=k_x^{(1)}\otimes k_x^{(2)}\).

## 2. The eight complementary vectors

There are three types of total multi-index.

For \(\gamma=3e_a\), its tensor group has dimension one, so it has no
complementary vector.

For \(\gamma=2e_a+e_b\), \(a\ne b\), set

\[
d_\gamma=\Delta e_\gamma^{(3)}
  =\sqrt{\frac23}u_{a,\gamma}
    +\frac1{\sqrt3}u_{b,\gamma},
\qquad
c_\gamma=-\frac1{\sqrt3}u_{a,\gamma}
    +\sqrt{\frac23}u_{b,\gamma}.
\]

Then \(\|c_\gamma\|=1\), \(\langle d_\gamma,c_\gamma\rangle=0\),
and \(Mc_\gamma=0\). There are six ordered pairs \((a,b)\), hence six
such vectors.

For \(\gamma=(1,1,1)\), abbreviate \(u_i=u_{i,\gamma}\). The remaining
two vectors are

\[
c_{111}^{(1)}=\frac{u_1-u_2}{\sqrt2},\qquad
c_{111}^{(2)}=\frac{u_1+u_2-2u_3}{\sqrt6}.
\]

Together with \(d_{111}=(u_1+u_2+u_3)/\sqrt3\), these form an
orthonormal basis of the three-dimensional group. Both complementary
vectors are killed by \(M\).

Let \(E:\mathbb C^8\to\mathcal H_1\otimes\mathcal H_2\) have these
eight columns. It follows, without a dimension assumption about the discarded
content, that

\[
E^*E=I_8,\quad ME=0,\quad
Q:=I_{18}-\Delta M=EE^*,\quad Q=Q^*=Q^2,\quad\operatorname{rank}Q=8.
\]

The equality \(Q=EE^*\) follows group by group from the displayed complete
orthonormal bases. Thus the eight-dimensional space is exactly \(\ker M\).

## 3. Complete reconstruction, including phases

For arbitrary complex tensor content \(\Psi\), define

\[
\mathcal A\Psi=(M\Psi,Q\Psi)
  \in \mathcal H_3\oplus\ker M.
\]

Its inverse is explicit:

\[
\boxed{\mathcal A^{-1}(f,q)=\Delta f+q,\qquad
       \Psi=\Delta(M\Psi)+Q\Psi.}
\]

The inverse statement holds for every \(f\in\mathcal H_3\) and
\(q\in\ker M\). Orthogonality gives the exact norm identity

\[
\|\Psi\|^2=\|M\Psi\|^2+\|Q\Psi\|^2.
\]

All maps are complex linear. In particular they retain complex phases; no
absolute-value operation is used. In complementary coordinates, the map is

\[
W=\begin{pmatrix}M\\E^*\end{pmatrix},\qquad
W^*=\begin{pmatrix}\Delta&E\end{pmatrix},\qquad
W^*W=WW^*=I_{18}.
\]

Thus \(\Sigma'=\mathcal H_3\oplus\ker M\) is an explicit enriched state
space with dimensions \(10+8=18\). There is no dimensional obstruction to
this full reconstruction.

The complement is invisible to direct reproduction precisely in the sense
\(MQ=0\). Its retained content still matters to any subsequent operator
that couples the reproduced and complementary spaces. Also the off-diagonal
entries of the projection \(\Delta M\) are fixed by the displayed adjoint
identity. For example, on a mixed two-dimensional group it is

\[
\Delta M=\begin{pmatrix}2/3&\sqrt2/3\\\sqrt2/3&1/3\end{pmatrix},
\qquad
Q=\begin{pmatrix}1/3&-\sqrt2/3\\-\sqrt2/3&2/3\end{pmatrix}.
\]

## 4. An explicit determinant-one convention

Order the reproduced multi-indices lexicographically in decreasing order:

\[
(300),(210),(201),(120),(111),(102),(030),(021),(012),(003).
\]

Group the domain basis by that order. Within a mixed group put its doubled
coordinate first and its single coordinate second; within the triple group
use \(u_1,u_2,u_3\). Order the output first by the ten reproduced coordinates,
then by the six mixed complementary vectors in the same multi-index order,
then by \(c_{111}^{(1)},c_{111}^{(2)}\).

The local two-dimensional coordinate matrix has rows
\((\sqrt{2/3},1/\sqrt3)\) and
\((-1/\sqrt3,\sqrt{2/3})\), hence determinant one. The triple-group
matrix with rows \(d_{111},c_{111}^{(1)},c_{111}^{(2)}\) has determinant one
because the cross product of its last two real rows equals its first row.
All single groups contribute one. Moving all reproduced rows first has
38 inversions; moving the two triple complementary rows after the later
three mixed complementary rows has 6 more. Both permutations together are
even. Consequently the full displayed coordinate map satisfies

\[
\boxed{W^*W=I_{18},\qquad\det W=1,\qquad W^{-1}=W^*.}
\]

This is an orientation choice for a unitary map between two explicitly
identified 18-dimensional spaces. A different basis convention can change
the determinant's phase; multiplying one complementary basis vector by a
unit complex number corrects it without changing \(Q\) or reconstruction.
Neither \(M\), which is rectangular, nor \(Q\), which has rank eight,
has determinant one: the determinant-one object here is the complete map
\(W\), which carries all of \(\Sigma'\).

## 5. Exact computational verification and scope

Run from the project root:

```sh
python3 scripts/check_compact_tensor_contraction.py > results/compact-tensor-contraction.json
```

The script uses only standard-library integer and rational arithmetic in
\(\mathbb Q(\sqrt2,\sqrt3)\). It constructs the actual 18-by-10 \(\Delta\)
and 18-by-8 \(E\), checks all the adjoint, complement, reconstruction and
projection identities above, and evaluates \(\det W=1\) by exact
elimination. The JSON includes the basis order and every nonzero coefficient
of \(\Delta\) and \(E\). The result is an algebraic certificate, not a
floating-point check.

This construction establishes the complete compact-weight factorization.
A dynamical operator on \(\Sigma'\) remains additional data. Once a
self-adjoint operator \(T\) on that space is supplied, \(W^*TW\) is
self-adjoint on the original tensor space, with the same spectrum. This
change of coordinates alone does not establish that either operator has
logarithmic derivative \(G'/G\); that separate identity must use the
arithmetic coefficients or an independently proved trace formula.
