# Independent audit of the uniform Gaussian theta certificate

Date: 2026-09-17. Files audited read-only:

- `scripts/check_uniform_theta_concavity.py`
- `results/uniform-theta-concavity.json`
- `notes/uniform-theta-route.md`

**Result: approved.** No substantive mathematical or interval-arithmetic error was found. An independent in-memory rerun, with filesystem writes disabled during the script's main function, reproduced the JSON certificate exactly. The result proves strict square-root log-concavity of the actual Gaussian theta kernel and every shifted degree-two Jensen inequality. It does not prove higher-degree hyperbolicity or RH/GRH.

## 1. What the exact computation certifies

The retained derivative polynomials obey

\[
P_{j+1}(x)=xP_j'(x)-xP_j(x),\qquad P_0(x)=x^2-2x.
\]

Thus they correctly compute derivatives with respect to u when x=nπe^u. With S_j=Σ_n r₂(n)P_j(nπe^u)e^(−nπe^u), the formulas implemented are exactly

\[
L'=\tfrac12+S_1/S_0,\quad
L''=S_2/S_0-(S_1/S_0)^2,
\]

and the standard fourth derivative of log S_0. The additive u/2 term contributes nothing to the fourth derivative. The program asserts a strictly positive lower bound for S_0 before every division.

Each mesh object is a whole interval [j/10000,(j+1)/10000], not a sample point. The maximum fourth-derivative upper bound is less than −14 on [0,1/10]. The minimum lower bound for Q=L′−uL″ is greater than 7/2500 on [1/10,1]. Dependencies between repeated interval expressions only enlarge these enclosures; they do not invalidate them.

## 2. Directed arithmetic and transcendental constants

All stored interval endpoints are integers divided by 10⁴⁰. Rational construction, addition, subtraction, multiplication by interval corners, reciprocal formation, and division round outward. Integer powers use repeated valid interval multiplication. No floating-point transcendental evaluation occurs.

Machin's identity is used with the correct sign reversal for the subtracted arctangent. Alternating sums ending at indices 31 and 32 give lower and upper bounds respectively. The subsequent rational-to-integer rounding preserves those directions. The displayed π interval in the JSON agrees with the independently recomputed interval.

For exp(−x), the code divides the argument interval by 512. Its asserted input range makes the reduced interval a subset of [0,1/2]. The degree-19 alternating Taylor polynomial lies below exp(−v), while degree 20 lies above. Interval Horner evaluation encloses both polynomials throughout the reduced interval. The lower bound is checked positive, and nine outward-rounded squarings recover valid bounds for exp(−x). The reciprocal used to obtain exp(u) therefore also has the correct orientation.

## 3. The infinite theta remainder is included

The retained n≤20 lattice counts are exact: any representation of such an n has both coordinates of absolute value less than 5, and the enumeration includes −5,…,5. For omitted n≥21, the elementary inequality r₂(n)≤4n suffices.

For j≤4, |P_j(x)|≤C_j x^(j+2) when x≥1. Because x^(j+2)e^(−x) decreases for x≥j+2, and nπe^u≥3n≥63, the omitted term is bounded by

\[
4C_j3^{j+2}n^{j+3}20^{-n}.
\]

Here e³>20 is justified by the finite Taylor inequality in the preceding certificate. The ratio between consecutive majorants is bounded by (22/21)⁷/20<1/10. Consequently the stated tail

\[
T_j=\frac{40}{9}C_j3^{j+2}\frac{21^{j+3}}{20^{21}}
\]

is valid uniformly for every u≥0. The script adds the symmetric enclosure [−T_j,T_j] before using each derivative. Thus no derivative tail has been silently discarded.

## 4. Evenness correctly resolves the endpoint u=0

Theta inversion gives

\[
W(-u)=W(u)+2\sinh(u/2).
\]

The differential operator (D²−1/4)/2 annihilates the extra term. Hence Φ extends evenly, and its positivity near zero makes L=log Φ even there. In particular L′(0)=L‴(0)=0.

Since L⁽⁴⁾<−14 on [0,1/10], integration gives L‴(u)<−14u. The identity Q′=−uL‴ then proves

\[
Q(u)>\frac{14}{3}u^3>0\qquad(0<u\le1/10).
\]

This avoids dividing uncertain interval bounds by small powers of u. Also

\[
\frac{d^2}{dv^2}\log\Phi(\sqrt v)
=-\frac{Q(\sqrt v)}{4v^{3/2}}<0
\]

for v>0. Evenness ensures a regular one-sided extension at v=0; its second logarithmic derivative there is L⁽⁴⁾(0)/12<0.

## 5. The analytic proof for u≥1 is valid

For y=πe^u>8, the leading n=1 term has

\[
Q_1=y(u-1)+\tfrac52+\frac2{y-2}+\frac{2uy}{(y-2)^2}>\tfrac52u.
\]

The last comparison follows because (y−5/2)(u−1)≥0 and the other added terms are positive.

The exact relative-tail factor

\[
A_n(y)=n^2+\frac{2n(n-1)}{y-2}
\]

has the stated bounds A_n≤4n²/3, |A_n′|≤n²/18, and |A_n″|≤n²/54. Differentiating with D_u=yD_y produces precisely the coefficients 4/9 and 32/3 in the first-derivative estimate, and 44/27, 160/9, and 256/3 in the second. Replacing yʲe^(−(n−1)y) by its value at y=8 is valid for j≤2.

The geometric estimates therefore give

\[
|R'|\le3072/31919<1/10,\qquad
|R''|\le97280/63757<2.
\]

For B=log(1+R), R≥0 implies |B′|<1/10 and |B″|<201/100. Combining these with Q_1 yields Q(u)>(39/100)u on u≥1. This is an estimate on the full infinite interval, not an extrapolation of the mesh computation.

## 6. The uniform moment implication and indexing are correct

Put V(v)=Φ(√v), I_p=∫₀∞v^(p−1)V(v)dv, and q(v)=−V′(v)/V(v). The concavity theorem gives q′>0. For p>1, integration by parts yields

\[
\mathbb E[q]=(p-1)I_{p-1}/I_p,
\quad \mathbb E[v]=I_{p+1}/I_p,
\quad \mathbb E[vq]=p
\]

under the positive probability density v^(p−1)V/I_p. Boundary terms vanish at zero because p>1 and V is finite and smooth there; all terms decay at infinity by the theta estimates. The covariance is strictly positive because both v and q(v) are strictly increasing and the density is positive throughout (0,∞). Thus

\[
I_{p-1}I_{p+1}/I_p^2<p/(p-1).
\]

Since M_n=I_(n+1/2)/2, choosing p=n+1/2 is valid for every integer n≥1 and gives

\[
\frac{M_{n-1}M_{n+1}}{M_n^2}<\frac{2n+1}{2n-1}.
\]

For the ordinary Taylor coefficients a_n=M_n/(2n)!, the standard Jensen derivative sequence is

\[
\gamma_n=G^{(n)}(0)=n!a_n=\frac{n!M_n}{(2n)!}.
\]

The factorial conversion in the note is exact:

\[
\frac{\gamma_{n-1}\gamma_{n+1}}{\gamma_n^2}
=\frac{2n-1}{2n+1}\frac{M_{n-1}M_{n+1}}{M_n^2}<1.
\]

The theorem at moment index n therefore proves the shifted quadratic at shift n−1. Equivalently, for every shift m≥0,

\[
J^{2,m}(x)=\gamma_m+2\gamma_{m+1}x+\gamma_{m+2}x^2
\]

has positive discriminant and positive coefficients, hence two distinct negative roots. Dividing all γ_n by a_0, as in the Appell note, changes none of these conclusions. This establishes degree two at every shift, not all polynomial degrees.

## 7. Determinant one and the adjoint: precise compatible statements

The user's determinant-one and adjoint requirements can be retained without conflating three different operator statements:

1. A **unitary transfer** satisfies U*U=I, equivalently U⁻¹=U*. Its determinant has modulus one; imposing det U=1 additionally fixes its phase. Unitarity is not self-adjointness.
2. A **positive Gram matrix** has the form H=T*T. It is self-adjoint and positive; if T is invertible it is positive definite. Moreover det H=|det T|², so an independently constructed adjoint pair T,T* with det T=1 supplies a positive determinant-one Gram matrix. What remains is proving that this Gram matrix is the required arithmetic matrix.
3. A **characteristic determinant** det(λI−H), or the Fredholm determinant encoding a zeta function, is a function of a spectral parameter and generally has zeros. It is not the same determinant as the determinant-one transfer invariant.

For each shifted quadratic proved here, its Hermite matrix is positive definite because its two roots are distinct and real. If its monic root power sums are p₁,p₂, then

\[
\mathsf H_2=\begin{pmatrix}2&p_1\\p_1&p_2\end{pmatrix},
\qquad \det\mathsf H_2=(r_1-r_2)^2>0.
\]

Consequently it admits an adjoint Gram factorization and can be normalized to determinant one by multiplication by (det H₂)^(−1/2). The normalized matrix is still self-adjoint and positive. This normalization is justified **after** the proved strict inequality; it does not establish positivity at unproved higher degrees.

More generally, a continuous Hermitian determinant-one path starting positive stays positive, as proved in the uniform Appell note. A specified adjoint Gram factorization with determinant-one transfer is a valid way to construct such positivity. Neither an endpoint determinant alone nor a determinant-one non-Hermitian transfer path supplies the required arithmetic identification.

## 8. Audit conclusion

The certificate and its mathematical consequences are rigorous within their stated scope. No correction is required to the main uniform-concavity or all-shift quadratic proofs. The result is substantial uniform progress over isolated finite-degree checks, but the universal quantifier over Jensen **degrees**, or the equivalent full Hankel positivity theorem, remains unresolved.
