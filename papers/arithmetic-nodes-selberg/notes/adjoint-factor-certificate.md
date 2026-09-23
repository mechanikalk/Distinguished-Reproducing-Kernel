# Certified adjoint factors for the first two logarithmic Hankel blocks

Date: 2026-09-17. This note constructs actual finite adjoint factors from the Gaussian theta arithmetic and proves that all radicals and inverses in the construction are valid. Positivity is certified by exact integral enclosures; it is not assumed in order to apply Cholesky decomposition.

Files:

- `scripts/check_adjoint_factor_certificate.py` — self-contained Python standard-library certificate.
- `results/adjoint-factor-certificate.json` — exact rational enclosures and factors.

The result covers both 3×3 blocks B₃⁽⁰⁾ and B₃⁽¹⁾, and therefore their leading 1×1 and 2×2 subblocks. It does not establish positivity at every size or prove RH/GRH.

## 1. Arithmetic coefficients and the certified matrices

Use the proved positive Gaussian theta kernel Φ, and define

\[
a_n=\frac1{(2n)!}\int_0^\infty\Phi(u)u^{2n}\,du,
\qquad G(w)=\sum_{n\ge0}a_nw^n.
\]

Near zero, define the real logarithmic coefficients by

\[
\frac{G'(w)}{G(w)}=\sum_{n\ge0}(-1)^n c_nw^n.
\]

The certificate first encloses a₀,…,a₆, then computes these coefficients through c₅ using power-series division. More explicitly, with r_n=(−1)ⁿc_n,

\[
r_n=\frac{(n+1)a_{n+1}-\sum_{k=1}^n a_kr_{n-k}}{a_0}.
\]

There is no use of a zeta zero or presumed spectral location in these definitions. For s=0,1, set

\[
B_3^{(s)}=(c_{i+j+s})_{0\le i,j<3}.
\]

For convenient numerical conditioning only, use E=diag(1,100,10000) and

\[
H^{(s)}=100^s E B_3^{(s)}E,
\qquad H^{(s)}_{ij}=100^{i+j+s}c_{i+j+s}.
\]

This is a fixed positive invertible congruence, so it preserves inertia.

**Certified theorem.** Both H⁽⁰⁾ and H⁽¹⁾, and hence both B₃⁽⁰⁾ and B₃⁽¹⁾, are positive definite. Their ordered LDL pivots δ₀,δ₁,δ₂ have the strict rational lower bounds

\[
\begin{array}{c|ccc}
s&\delta_0&\delta_1&\delta_2\\\hline
0&1/10&13/100&3/100\\
1&9/100&7/100&1/125
\end{array}
\]

where every entry in the table is a lower bound, not an equality. The full rational intervals are recorded in the JSON. Undoing the conditioning gives lower bounds for the original B matrices:

\[
\begin{array}{c|ccc}
s&\delta_0(B)&\delta_1(B)&\delta_2(B)\\\hline
0&1/10&13/10^6&3/10^{10}\\
1&9/10^4&7/10^8&8/10^{13}.
\end{array}
\]

## 2. Explicit adjoint factors, without presumed positivity

For either certified matrix H=(h_ij), define

\[
\begin{aligned}
\delta_0&=h_{00},&
\ell_{10}&=h_{01}/\delta_0,&
\ell_{20}&=h_{02}/\delta_0,\\
\delta_1&=h_{11}-h_{01}^2/\delta_0,&
\ell_{21}&=(h_{12}-h_{02}h_{01}/\delta_0)/\delta_1,\\
\delta_2&=h_{22}-h_{02}^2/\delta_0
 -(h_{12}-h_{02}h_{01}/\delta_0)^2/\delta_1.
\end{aligned}
\]

The exact interval computation proves that each δ is strictly positive before it is used as a divisor or a square root. Set

\[
L=\begin{pmatrix}1&0&0\\\ell_{10}&1&0\\\ell_{20}&\ell_{21}&1\end{pmatrix},
\qquad D=\operatorname{diag}(\delta_0,\delta_1,\delta_2),
\qquad R=D^{1/2}L^T.
\]

Direct multiplication, equivalently elementary elimination, proves the exact identities

\[
\boxed{\quad H=LDL^T=R^TR=R^*R.\quad}
\]

All entries are real. Thus R and its transpose are a specified adjoint pair for the actual arithmetic matrix. The JSON includes rational interval enclosures of every entry of R, computed with integer-square-root bounds. These intervals describe the factors defined by the exact formulas above; they are not substituted as approximate factors in the identity.

## 3. Determinant-one normalization compatible with every certified leading block

The preferred normalization uses the pivots rather than a scalar determinant root:

\[
\boxed{\quad S=RD^{-1/2},\qquad
A=D^{-1/2}HD^{-1/2}=S^*S.\quad}
\]

The diagonal entries of S are all exactly one. In particular,

\[
S=\begin{pmatrix}
1&\sqrt{\delta_0/\delta_1}\,\ell_{10}&
  \sqrt{\delta_0/\delta_2}\,\ell_{20}\\
0&1&\sqrt{\delta_1/\delta_2}\,\ell_{21}\\
0&0&1
\end{pmatrix},
\]

and

\[
\boxed{\quad\det S=1,\qquad A=A^*>0,\qquad\det A=1.\quad}
\]

These equations meet the determinant-one and adjoint-Gram conditions simultaneously for the certified blocks. They follow from explicit arithmetic factors whose pivots have already been proved positive.

For a readable view of the actual factors, the certificate gives the following outward-rounded rational enclosures; every decimal endpoint here is exact with denominator 10⁶:

\[
\begin{array}{c|ccc}
s&S_{01}&S_{02}&S_{12}\\\hline
0&[0.839801,0.839802]&[3.945152,3.945153]&[5.848630,5.848631]\\
1&[2.638266,2.638267]&[19.960357,19.960359]&[9.459550,9.459552].
\end{array}
\]

Both S matrices have diagonal entries exactly one and lower-triangular entries exactly zero. Their adjoints are their transposes. The exact factors remain defined by the integral coefficients and radicals above, not by selecting points from these intervals.

This normalization is compatible with leading blocks. The first k pivots and the leading k×k part of L or R are determined solely by the first k×k part of H. Therefore the leading k×k block of S is exactly the factor obtained by applying the same construction directly in dimension k. Since S is upper triangular, the leading block of S* S is also that factor's Gram matrix. Thus the determinant-one normalized matrices agree at dimensions 1,2,3; no independent scalar normalization is introduced at each dimension.

The positive conditioning E cancels from S. Indeed, under H↦K EHE with K>0 and E positive diagonal, one has R↦√K RE and δ_j↦K E_jj²δ_j. Hence RD⁻¹ᐟ² is unchanged. The displayed S is therefore the same canonical pivot-normalized factor whether computed from B or from the conditioned matrix H.

A scalar alternative is T=(δ₀δ₁δ₂)⁻¹ᐟ⁶R, which also has determinant one, but normalizes H by a common scalar and is not the normalization used for compatibility across dimensions.

These are adjoint Gram factors. They are generally not unitary: S* need not equal S⁻¹. If an additional transfer condition requires inverse=adjoint, that is a separate condition; imposing it on this same S would force S* S=I. No such additional identity is claimed.

## 4. Exact interval evaluation of the theta coefficients

Write x=nπe^u and

\[
\Phi(u)=\frac12e^{u/2}\sum_{n\ge1}r_2(n)(x^2-2x)e^{-x}.
\]

Define rational-coefficient polynomials Q_j by

\[
Q_0(x)=x^2-2x,\qquad
Q_{j+1}(x)=xQ_j'(x)+(1/2-x)Q_j(x).
\]

Then for 0≤j≤6,

\[
\Phi^{(j)}(u)=\frac12e^{u/2}\sum_{n\ge1}r_2(n)Q_j(nπe^u)e^{-nπe^u}.
\]

The program evaluates these expressions with rational intervals. It retains n≤20 and includes an explicit enclosure for every omitted derivative term.

If C_j is the sum of absolute coefficients of Q_j, then |Q_j(x)|≤C_j x^(j+2) for x≥1. For n≥21 and u≥0, use r₂(n)≤4n, πe^u>3, and the decreasing function x^(j+2)e^(−x) for x≥j+2. This gives the derivative-series remainder, before the e^(u/2)/2 prefactor,

\[
\left|\sum_{n\ge21}r_2(n)Q_j(nπe^u)e^{-nπe^u}\right|
\le \frac{40}{9}C_j3^{j+2}\frac{21^{j+3}}{20^{21}}.
\]

Here e³>20, and the consecutive majorant ratio is at most (22/21)⁹/20<1/10, since j≤6. The symmetric interval given by this tail is added before multiplying by the prefactor.

For f_n(u)=Φ(u)u^(2n)/(2n)!, the required derivatives are

\[
f_n^{(j)}(u)=\sum_{k=0}^{\min(j,2n)}
\binom jk\Phi^{(j-k)}(u)\frac{u^{2n-k}}{(2n-k)!}.
\]

Thus the certificate uses explicit interval expressions for every derivative appearing in the quadrature remainder; it does not estimate them from numerical differences.

## 5. Rigorous integration on [0,4]

The interval is divided into cells of width h=1/200. On each cell centered at m, Taylor's theorem through degree five and symmetry give

\[
\int_{m-h/2}^{m+h/2}f_n(u)\,du
=h f_n(m)+\frac{h^3}{24}f_n''(m)
 +\frac{h^5}{1920}f_n^{(4)}(m)+E,
\]

with

\[
|E|\le\frac{h^7}{322560}
 \sup_{|u-m|\le h/2}|f_n^{(6)}(u)|.
\]

The constant is exact: the sixth-order pointwise remainder is at most sup|f⁽⁶⁾||u−m|⁶/6!, and its symmetric integral is h⁷/(2⁶·7!)=h⁷/322560. The sixth derivative is enclosed on the whole cell, not just at the midpoint. The remainder and every arithmetic rounding error are included with outward directions.

This bounds a₀,…,a₆ simultaneously. No uncontrolled Simpson error, floating-point quadrature, or presumed asymptotic cancellation is used.

## 6. Rigorous integration tail after u=4

For u≥0 and t=e^u, put r=e^(−πt)<1/20. Since r₂(n)≤4n,

\[
\Phi(u)\le2π^2e^{5u/2}\sum_{n\ge1}n^3r^n.
\]

The exact identity Σn³rⁿ=r(1+4r+r²)/(1−r)⁴ gives Σn³rⁿ<2r on this range. Since π²<10 and π>3,

\[
\Phi(u)<40e^{5u/2}e^{-3e^u}.
\]

The coefficient weight satisfies u^(2n)/(2n)!≤e^u for every n≥0. Also e⁴>50, as follows from e>8/3. Substituting t=e^u and using t^(5/2)≤t³ therefore proves the same tail bound for each coefficient:

\[
\begin{aligned}
\int_4^\infty f_n(u)\,du
&<40\int_{50}^\infty t^3e^{-3t}\,dt\\
&<\frac{40}{20^{50}}
\left(\frac{50^3}{3}+\frac{50^2}{3}+\frac{100}{9}+\frac2{27}\right).
\end{aligned}
\]

The last inequality uses e^(−150)<20⁻⁵⁰. The program adds this positive rational tail enclosure to each coefficient interval.

## 7. Directed arithmetic and square roots

Every interval endpoint is an integer divided by 10⁵⁰. Addition, subtraction, multiplication, reciprocal formation, polynomial evaluation, power-series division, and LDL elimination round outward. The interval for π follows from Machin's identity with alternating arctangent sums ending at indices 41 and 42.

To enclose exp(−x), the program divides x by 512 and uses alternating Taylor polynomials of degrees 29 and 30 on [0,1/2], then performs nine outward-rounded squarings. For x≥120 it uses 0≤exp(−x)<20⁻⁴⁰<10⁻⁵⁰, which avoids unnecessary evaluation of negligible exponentials. The argument-range and positive-denominator requirements are checked explicitly.

For a positive interval [l/S,h/S], its square root is enclosed by floor(sqrt(lS))/S and ceil(sqrt(hS))/S, using only integer square roots. This gives the factor intervals in the JSON. Exact interval comparisons prove every pivot lower bound displayed in Section 1.

The program also explicitly asserts the finite Taylor bounds e³>20 and e>8/3, the rational inequality (8/3)⁴>50, the endpoint consequences π>3 and π²<10, and (1+4/20+1/400)/(1−1/20)⁴<2. All six readable factor enclosures in Section 3 are checked against the full intervals by exact rational assertions. The final rerun passed these assertions and regenerated the certificate.

## 8. Scope of the construction

The output supplies explicit real adjoint factors, positive arithmetic Gram matrices, and determinant-one pivot normalizations for two genuine nontrivial 3×3 arithmetic blocks. Their first two principal blocks are compatible with the same construction.

For a larger dimension, the same positive adjoint-factor construction is valid only while all pivots remain positive. General indefinite LDL elimination can also use negative nonzero pivots, but that does not give the real positive adjoint factors required here. The present certificate proves positive pivots through dimension three for shifts zero and one. It does not prove the required positivity for every dimension, and it does not identify a unitary transfer or a complete zeta-zero operator. A uniform extension remains the precise outstanding theorem.
