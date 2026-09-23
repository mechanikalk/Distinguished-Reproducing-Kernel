# Uniform Appell recurrences: exact propagation criterion and a Jacobi obstruction

Date: 2026-09-17. This note uses the revised article's proved positive theta moments and its entire function

\[
G(w)=\sum_{k\ge0}a_kw^k,\qquad a_k=M_k/(2k)!>0,\qquad \operatorname{ord}G\le\tfrac12.
\]

It derives exact recurrences without using zero locations. It proves that the associated Appell polynomials cannot themselves be an ordinary orthogonal/Jacobi polynomial family. A different fixed positive moment operator built from the logarithmic derivative remains possible, subject to a separate all-degree positivity criterion.

## 1. Appell normalization and exact generating function

Put

\[
\gamma_k=\frac{k!a_k}{a_0},\qquad \gamma_0=1,
\qquad P_n(y)=\sum_{k=0}^n\binom nk\gamma_k y^{n-k}.
\]

These are monic polynomials with positive coefficients. Their exponential generating function and derivative relation are

\[
\sum_{n\ge0}P_n(y)\frac{t^n}{n!}
 =e^{yt}\frac{G(t)}{a_0},\qquad
P_n'(y)=nP_{n-1}(y).
\]

The generating identity follows by multiplying the two absolutely convergent power series. It gives the derivative identity coefficient by coefficient. The relation to the article's Jensen polynomials is exactly

\[
P_n(y)=\frac{y^n}{a_0}J_n(1/y).
\]

Since all leading and constant coefficients are positive, reversing the polynomial preserves the statement that all its zeros are negative real. Thus this Appell formulation is the same finite-degree problem, not a new approximation.

## 2. Cumulants and the full recurrence

In a disk about zero where G does not vanish, define the real numbers κ_m by

\[
\log\frac{G(t)}{a_0}=\sum_{m\ge1}\kappa_m\frac{t^m}{m!}.
\]

This is a local definition using a_0>0 and needs no global zero theorem. Differentiating the generating function gives, for every n≥0,

\[
\boxed{\quad
P_{n+1}(y)=(y+\kappa_1)P_n(y)
 +\sum_{j=1}^n\binom nj\kappa_{j+1}P_{n-j}(y).
\quad}
\]

Every cumulant is an explicit polynomial in the theta coefficients. In particular,

\[
\kappa_1=\gamma_1,\qquad
\kappa_2=\gamma_2-\gamma_1^2,\qquad
\kappa_3=\gamma_3-3\gamma_1\gamma_2+2\gamma_1^3.
\]

The general recursion is

\[
\kappa_{n+1}=\gamma_{n+1}
 -\sum_{j=0}^{n-1}\binom nj\kappa_{j+1}\gamma_{n-j}.
\]

The certified degree-two inequality proves κ_2<0, while κ_1>0 is immediate. Higher recurrence terms do not disappear by either fact. Their cumulative effect is exactly what a uniform propagation argument must control.

## 3. Why a three-term Jacobi recurrence cannot be the answer for these P_n

**Proposition.** The Gaussian-theta Appell sequence P_n cannot satisfy a monic three-term recurrence

\[
P_{n+1}(y)=(y-\alpha_n)P_n(y)-\beta_nP_{n-1}(y)
\qquad(n\ge1)
\]

with the usual initial identity P_1=y−α_0, even if positivity of β_n is not assumed. In particular P_n cannot be the monic orthogonal polynomials of a positive measure with infinite support, or the characteristic polynomials of the successive leading principal minors of a single Jacobi matrix.

**Proof.** Differentiate the recurrence and use the Appell derivative identities:

\[
P_n(y)=(y-\alpha_n)P_{n-1}(y)
 -\frac{n-1}{n}\beta_nP_{n-2}(y).
\]

For n≥2, compare with the recurrence at n−1. Independence of the monic polynomials of degrees n−1 and n−2 gives

\[
\alpha_n=\alpha_{n-1},\qquad
\beta_n=\frac n{n-1}\beta_{n-1}.
\]

For n=1 the differentiated identity gives P_1=y−α_1, hence α_1=α_0. Therefore α_n=α and β_n=nβ for all n. The generating function then satisfies

\[
\frac{G'(t)}{G(t)}=-\alpha-\beta t,
\qquad
G(t)=a_0\exp(-\alpha t-\beta t^2/2).
\]

If β≠0, this entire function has order two. If β=0 and α≠0, it has order one. Both contradict order(G)≤1/2. The remaining case α=β=0 makes G constant, contradicting a_1>0. This proves the assertion. □

The same conclusion follows directly by comparing the full recurrence in Section 2: a three-term recurrence forces all κ_m for m≥3 to vanish. In the positive-measure case, β=−κ_2>0 and the generating function is the Gaussian/Hermite generating function; it is not the theta function here.

This obstruction is specifically about **these Appell polynomials**. It does not exclude a Jacobi realization for another moment sequence, a full nontridiagonal matrix construction, or an operator representing G'/G. Those are different constructions with different positivity obligations.

## 4. Exact interlacing propagation and finite arrowhead matrices

Assume P_n has distinct real roots

\[
r_1<\cdots<r_n.
\]

The derivative identity says that these are exactly the critical points of P_{n+1}. Since the polynomials are monic, strict real-rootedness with one new root in each of the n+1 complementary intervals is equivalent to

\[
\boxed{\qquad
\eta_{n,j}:=\frac{P_{n+1}(r_j)}{P_n'(r_j)}<0
\quad(1\le j\le n).
\qquad}
\]

To verify this, the derivative P_n'(r_j) has sign (−1)^{n−j}. The displayed condition makes the critical values of P_{n+1} alternate between the required strict maxima and minima. The intermediate value theorem gives one zero in each interval, including the two unbounded intervals. Conversely, strict interlacing gives precisely these critical-value signs. Positivity of all coefficients then makes every real root negative. Non-strict boundary cases can be treated by limits; the displayed statement is the exact strict propagation test.

The full cumulant recurrence reduces these residues to

\[
\boxed{\quad
\eta_{n,j}=\kappa_2+
\frac{\displaystyle\sum_{m=2}^n\binom nm\kappa_{m+1}P_{n-m}(r_j)}
 {P_n'(r_j)}.
\quad}
\]

Here the m=1 term became κ_2 P_n'(r_j) because P_n'=nP_{n−1}. Thus a useful, explicit sufficient condition at every degree would be

\[
\left|\sum_{m=2}^n\binom nm\kappa_{m+1}P_{n-m}(r_j)\right|
 <(-\kappa_2)|P_n'(r_j)|
\quad\text{for all }n,j.
\]

That absolute-value estimate is stronger than necessary. The preceding signed residue inequalities are the exact condition. Neither has been proved uniformly for the Gaussian theta moments.

There is an immediate self-adjoint interpretation at each finite step. Partial fractions give

\[
\frac{P_{n+1}(y)}{P_n(y)}
 =y+\kappa_1+\sum_{j=1}^n\frac{\eta_{n,j}}{y-r_j}.
\]

If every η_{n,j}<0, form the real symmetric arrowhead matrix

\[
\mathcal A_{n+1}=
\begin{pmatrix}
r_1&&0&\sqrt{-\eta_{n,1}}\\
&\ddots&&\vdots\\
0&&r_n&\sqrt{-\eta_{n,n}}\\
\sqrt{-\eta_{n,1}}&\cdots&\sqrt{-\eta_{n,n}}&-\kappa_1
\end{pmatrix}.
\]

Its Schur complement proves

\[
\det(yI-\mathcal A_{n+1})=P_{n+1}(y).
\]

The residue sum is fixed:

\[
\sum_{j=1}^n\eta_{n,j}=n\kappa_2<0,
\]

as follows from the coefficient of 1/y at infinity. The already certified κ_2<0 therefore proves a negative **sum**, not negativity of every residue. Individual signs are the missing all-degree statement. Even if finite matrices are recursively constructed, a single infinite self-adjoint limit would still need compatible domains and convergence estimates.

## 5. A different uniform route: logarithmic-derivative moments

The root investigation develops the distinct sequence

\[
\frac{G'(w)}{G(w)}=\sum_{n\ge0}(-1)^n b_n w^n,
\qquad b_n=\frac{(-1)^n\kappa_{n+1}}{n!}.
\]

The two nested Hankel families are

\[
B_d^{(0)}=(b_{i+j})_{0\le i,j<d},\qquad
B_d^{(1)}=(b_{i+j+1})_{0\le i,j<d}.
\]

The proposed equivalence between positivity of both families at every size and negative-real zeros of G is valid. Here is an independent bounded-operator audit of the sufficient direction, avoiding an unproved moment-representation assumption.

Define L(x^n)=b_n on real polynomials. Positivity of the first family makes ⟨p,q⟩=L(pq) a positive semidefinite form. Multiplication T₀p=xp is symmetric. Null vectors are preserved because

\[
\|T_0p\|^2=\langle p,T_0^2p\rangle=0
\]

when ||p||=0, by the Cauchy–Schwarz inequality for the positive semidefinite form. Thus T₀ descends to the quotient by null vectors. The second family gives ⟨p,T₀p⟩≥0.

For every sufficiently small ρ>0, analyticity of G'/G around zero gives |b_n|≤Cρ⁻ⁿ. For a fixed polynomial p,

\[
\|T_0^k p\|^2=L(x^{2k}p^2)\le C_p\rho^{-2k}.
\]

Repeated Cauchy–Schwarz using symmetry gives

\[
\|T_0p\|\le
\|T_0^{2^m}p\|^{1/2^m}
\|p\|^{1-1/2^m}.
\]

Letting m tend to infinity proves ||T₀p||≤ρ⁻¹||p||. Hence T₀ extends to a bounded positive self-adjoint operator T on the Hilbert completion. With ξ the class of 1,

\[
b_n=\langle\xi,T^n\xi\rangle,
\qquad
\frac{G'(w)}{G(w)}=
\langle\xi,(I+wT)^{-1}\xi\rangle
\]

initially near zero. The right side is analytic off the negative real axis. Meromorphic continuation of the identity therefore excludes all off-axis zeros of G; G(0)>0 and positive coefficients exclude zero and positive real zeros.

Conversely, if G has only negative zeros, its genus-zero product gives

\[
G(w)=a_0\prod_j(1+x_jw),\qquad x_j>0,
\qquad\sum_jx_j<\infty,
\]

and b_n=Σ_j x_j^{n+1}. Both Hankel families are then Gram matrices of monomials for positive atomic weights. This construction is compatible with the Appell/Jacobi obstruction: any orthogonal polynomials obtained from the b_n moment functional are not asserted to be P_n.

The first scalar shifted condition is b_1=−κ_2>0, already certified. The next determinant includes

\[
b_0b_2-b_1^2=\tfrac12\kappa_1\kappa_3-\kappa_2^2\ge0.
\]

Thus alternating cumulant signs alone are weaker than the required matrix positivity. The matrices supply the missing correlations between cumulants.

## 6. No universal coefficientwise stability margin

There is no universal positive relative-coefficient tolerance under which all-degree Jensen real-rootedness is preserved, even for entire positive-coefficient functions of order one-half. A simple exact example shows why finite coefficients and numerical margins cannot substitute for a uniform theorem.

Take

\[
G_*(w)=\cosh\sqrt w=\sum_{k\ge0}\frac{w^k}{(2k)!}.
\]

Its zeros are the negative numbers −π²(j+1/2)², j≥0. Fix any ε>0. For sufficiently large N≥2, form

\[
\widetilde G_N(w)=G_*(w)+\frac{\varepsilon w^N}{(2N)!}.
\]

Only the Nth coefficient changes, by the relative factor 1+ε. The first N−1 coefficients agree exactly; the new function still has positive coefficients and order one-half. Moreover it tends to G_* locally uniformly as N tends to infinity.

For a polynomial with negative real zeros, Newton's inequalities require log-concavity of its coefficients divided by the binomial coefficients. Applied to the degree-N Jensen polynomial, this requires

\[
\gamma_{N-1}^2\ge\gamma_{N-2}\gamma_N.
\]

For this last three-coefficient instance, no general Newton theorem is needed: write the negative roots as −u_j with u_j>0. The top coefficients are proportional to 1, Σu_j, and Σ_{i<j}u_i u_j. The displayed normalized inequality is exactly NΣu_j²≥(Σu_j)², which is Cauchy–Schwarz.

For G_*, γ_k=k!/(2k)!, and direct cancellation gives

\[
\frac{\gamma_{N-1}^2}{\gamma_{N-2}\gamma_N}
 =\frac{2N-1}{2N-3}=1+\frac2{2N-3}.
\]

Therefore the perturbed degree-N Jensen polynomial fails this necessary inequality whenever ε>2/(2N−3). It has nonreal zeros. By the proved Jensen equivalence, the entire perturbed function cannot have only negative real zeros either.

This counterexample concerns the stated positive-coefficient/order class. It does not assert that the perturbed coefficients are moments of the particular Gaussian theta kernel, or even of a positive Fourier density. Its point is precise: an all-degree coefficient-stability argument needs additional structure, and neither compact-uniform closeness nor a uniform small relative error in the coefficients supplies that structure by itself.

## 7. How a determinant-one closure invariant could prove positivity

The user's proposed determinant-one invariant has a precise sufficient use in this program. It must be applied to a continuous **Hermitian matrix path connected to a positive matrix**, not just to the determinant of its endpoint.

**Proposition (determinant-one continuation).** For a fixed finite dimension d, let A_d(t), 0≤t≤1, be a continuous path of Hermitian matrices. Suppose A_d(0) is positive definite and det A_d(t)=1 for every t. Then A_d(t) is positive definite for every t.

**Proof.** The ordered eigenvalues of a Hermitian matrix depend continuously on its entries. They start positive. A negative or zero eigenvalue at a later point would force some eigenvalue to pass through zero, at which point the determinant would vanish. This contradicts det A_d(t)=1. Equivalently, inertia is locally constant on the nonsingular Hermitian matrices. □

The constant value 1 is a convenient exact invariant; nonvanishing determinant everywhere on the path already suffices. A genuinely uniform construction of such paths for every dimension, with endpoints equal to the arithmetic Hermite matrices up to specified positive scalar factors or invertible congruences, would prove the required matrix positivity and close that route. The remaining obligation would be concrete: derive each path, its Hermiticity, its determinant conservation, and its arithmetic endpoint from the node or theta data without assuming the desired positivity.

There are three necessary distinctions:

- **Endpoint determinant alone.** For d≥2, diag(−1,−1,1,…,1) has determinant 1 and is indefinite or negative definite, not positive definite. The connection through nonsingular Hermitian matrices to the positive cone matters.
- **A special-linear path without Hermiticity.** The real rotation matrix R(t) with angle πt has determinant 1 and connects I₂ to −I₂, but its interior is not symmetric. Thus a determinant-one transfer path does not by itself preserve Hermitian positivity.
- **Renormalizing the determinant.** Multiplication by a positive scalar, or congruence by an invertible matrix, preserves inertia. It cannot turn an indefinite arithmetic matrix positive. Rescaling by a determinant root also cannot continue through a zero determinant. A normalization valid only after assuming positivity does not prove positivity.

For example, an independently obtained factorization

\[
A_d(t)=S_d(t)^*S_d(t),\qquad \det S_d(t)=1,
\]

would give a positive determinant-one path immediately. If its endpoint is proved to equal the relevant arithmetic matrix after a specified normalization, it supplies exactly the missing positivity. Defining S_d by the positive square root or Cholesky factor of that arithmetic matrix would instead assume the property at issue.

The matrix to which the invariant belongs must be named. A determinant-one geometric carrier or Weyl transfer may be useful in constructing such a path, but its determinant is not automatically the determinant of the Hermite matrix or the zeta spectral pencil. Transfer matrices can have determinant one while their boundary-condition determinants still vanish. The proposed invariant is therefore a potentially useful continuation mechanism, with an explicit remaining arithmetic identification.

## 8. Status

The recurrence, three-term obstruction, strict interlacing residue test, finite arrowhead identity, logarithmic-moment operator audit, stability counterexample, and determinant-one continuation principle are unconditional. Useful remaining uniform targets are:

1. prove every exact Appell residue η_{n,j} has the required sign, controlling all higher cumulants; or
2. prove both nested logarithmic-derivative Hankel families positive semidefinite at every size; or
3. construct determinant-one Hermitian paths from positive starting matrices to explicitly identified arithmetic matrices at every dimension.

The degree-two certificate starts these routes but proves neither uniform assertion. No RH/GRH conclusion is claimed.
