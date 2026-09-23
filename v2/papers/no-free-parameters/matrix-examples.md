# Determinant-one matrices in CH¹, CH² and CH³

September 18, 2026. **Result:** the examples have determinant one in all three
dimensions. Their ordinary Bergman coefficient kernels transform with the
coordinate Jacobian; the induced pullback cancels that factor exactly in all
three dimensions. These matrix calculations do not produce a CH³-specific
constant residual multiplier or establish a whole-state DRK realization.

## Conventions

Use homogeneous vectors `(z,1)` and `J_n = diag(I_n,-1)`. A matrix M with
`M* J_n M = J_n` and `det M = 1` belongs to SU(n,1). The negative projective
lines give the ball model of CHⁿ. This is the standard model, with coordinate
order chosen so the negative entry is last; see
[Cao–Gongopadhyay, §2.1](https://arxiv.org/pdf/1002.2479).

Track the ordinary Bergman kernel shape

\[
 K_n(z,w)=A_n(1-z\cdot\overline w)^{-(n+1)},\qquad A_n\ne0.
\]

The exponent n+1 is the unweighted ball Bergman exponent; see
[Zhao–Zhu, Theorem 41 with weight zero](https://arxiv.org/pdf/math/0611093).
Every ratio below is independent of the fixed coefficient A_n. We do not
choose an inner product, a measure, or a compensating normalization to make a
reproducing integral work. The test is the geometric matrix action itself.

## The three explicit matrices

Use the same nontrivial boost in the first and last homogeneous coordinates:

\[
 M_1=\frac14\begin{pmatrix}5&3\\3&5\end{pmatrix},\qquad
 M_2=\frac14\begin{pmatrix}5&0&3\\0&4&0\\3&0&5\end{pmatrix},\qquad
 M_3=\frac14\begin{pmatrix}5&0&0&3\\0&4&0&0\\0&0&4&0\\3&0&0&5\end{pmatrix}.
\]

For each matrix, the nontrivial block has determinant `(25−9)/16=1` and
preserves `diag(1,−1)`; the intervening coordinates are fixed. Thus

\[
 \det M_n=1,\qquad M_n^*J_nM_n=J_n\quad(n=1,2,3).
\]

The induced maps are

\[
\begin{aligned}
 F_1(z_1)&=\frac{5z_1+3}{3z_1+5},\\
 F_2(z_1,z_2)&=\frac{(5z_1+3,\,4z_2)}{3z_1+5},\\
 F_3(z_1,z_2,z_3)&=\frac{(5z_1+3,\,4z_2,\,4z_3)}{3z_1+5}.
\end{aligned}
\]

Put `s(z)=(3z₁+5)/4`, which is nonzero throughout the ball. The derivative is
lower triangular, with first diagonal entry `1/s(z)^2` and all remaining
diagonal entries `1/s(z)`. Hence:

| Complex dimension | Homogeneous matrix size | Kernel power | Affine Jacobian j_n(z) |
| --- | --- | --- | --- |
| 1 | 2 × 2 | 2 | `(4/(3z₁+5))²` |
| 2 | 3 × 3 | 3 | `(4/(3z₁+5))³` |
| 3 | 4 × 4 | 4 | `(4/(3z₁+5))⁴` |

Preservation of the Hermitian form gives the exact pair identity

\[
 1-F_n(z)\cdot\overline{F_n(w)}
 =\frac{1-z\cdot\overline w}{s(z)\overline{s(w)}}.
\]

Consequently, with `p=n+1`,

\[
 K_n(F_nz,F_nw)
 =s(z)^p\overline{s(w)}^pK_n(z,w),
\]
\[
 \boxed{j_n(z)\overline{j_n(w)}K_n(F_nz,F_nw)=K_n(z,w).}
\]

This cancellation holds for all interior z,w in dimensions 1, 2 and 3, by
the displayed algebraic identities. The Jacobian is computed from the same
map; it is not a freely chosen scalar correction. The identity expresses
coordinate covariance of the kernel with its determinant-line factors.

## Exact numbers at the origin

All three maps send the origin to `(3/5,0,…)`. The following ratios retain
the same arbitrary A_n throughout:

| n | det M_n | j_n(0) | K_n(F_n0,F_n0) / K_n(0,0) | Ratio after Jacobian pullback |
| --- | --- | --- | --- | --- |
| 1 | 1 | 16/25 | 625/256 | 1 |
| 2 | 1 | 64/125 | 15625/4096 | 1 |
| 3 | 1 | 256/625 | 390625/65536 | 1 |

The raw coefficient ratio is **not a constant c multiplying the entire
kernel**. For example, at `z=w=(1/3,0,…)` it is instead `(9/4)^(n+1)`:
81/16, 729/64 and 6561/256. A value read at the origin must not be identified
with the constant residual c in a failed DRK closure output.

## Complex rotations and compositions

For a second family take `u=(3+4i)/5`, so `|u|=1`, and

\[
 R_n=\operatorname{diag}(u,I_{n-1},\overline u).
\]

Again `R_n* J_n R_n=J_n` and `det R_n=1`. Its ball action is
`(z₁,…,z_n) ↦ (u²z₁,uz₂,…,uz_n)`. The pair base and raw coefficient kernel
are unchanged; the Jacobian is `u^(n+1)`, whose modulus squared is one.
This checks phases as well as the real boost. The composed matrices `R_n M_n`
are also checked, with complex denominators and nonzero off-diagonal inputs.

## Why the Jacobian has power n+1

For a general block matrix `M=[[A,b],[r,d]]`, set
`s(z)=rz+d` and `F(z)=(Az+b)/s(z)`. Differentiation gives
`DF=(A−F r)/s`. Multiplying M on the left by `[[I,−F],[0,1]]`
and on the right by `[[I,z],[0,1]]` gives `[[A−F r,0],[r,s]]`.
Both multiplying matrices have determinant one, so

\[
 \det M=s\det(A-Fr),\qquad
 \det DF(z)=\frac{\det M}{s(z)^{n+1}}.
\]

Thus the distinction between the homogeneous determinant and the coordinate
Jacobian is a consequence of projective coordinates, not a CH³ anomaly.
For the paired holomorphic/antiholomorphic kernel covariance, the weaker
condition `|det M|=1` already suffices alongside preservation of J; its
determinant phase cancels between the two factors.

## What this establishes for the DRK investigation

These matrices are explicit symmetries of prescribed geometries. They have
not been constructed as the DRK whole-state action. No produced state,
admitted domain or boundary residue is specified by this computation.
Consequently the exact pullback identity is neither a full DRK pass nor a
counterexample to joint selection from the datum. It also supplies no forced
constant `c₃ ≠ 1`: that would have to arise in the actual closure operation,
not from confusing the homogeneous determinant with the coordinate Jacobian.
The earlier independently normalized Hilbert trial remains rejected as
constructed; these matrix calculations do not reinstate it.

## Verification

[check_matrix_examples.py](../../scripts/check_matrix_examples.py) uses exact
rational and Gaussian-rational arithmetic. It verifies nine matrices: the
boost, rotation and their composition in each dimension. At five points per
matrix it checks the directly differentiated Jacobian against the block
determinant formula. All 25 ordered point pairs per matrix check the pair
identity, raw kernel gain and exact induced pullback: **45 Jacobians and
225 ordered kernel pairs**, including genuinely complex inputs.

The full covariance statement follows from the algebra above; finite probes
are independent checks of these explicit examples, not a substitute for that
argument. These new matrix calculations are not yet Lean formalizations.
Run `make matrices`; the reproducible snapshot is
[matrix-examples-results.json](verification/matrix-examples-results.json).
