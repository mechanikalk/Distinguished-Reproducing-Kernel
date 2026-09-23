# Adjoint factors from the logarithmic kernel: a sharper one-family criterion

Date: 2026-09-17. The statements proved below sharpen the finite-matrix target and give its exact analytic kernels. They do not prove positivity of those matrices for the Gaussian theta coefficients in every dimension.

## 1. Standing data and the genuine improvement

The revised manuscript has already proved

\[
G(w)=\sum_{k\ge0}a_kw^k
=\int_0^\infty\Phi(u)\cosh(u\sqrt w)\,du,
\qquad a_k>0,\qquad\operatorname{ord}G\le\tfrac12<1.
\]

The square-root notation denotes the entire power series for cosh; it does not impose a branch. The positive density Phi has the previously established superexponential decay. Put

\[
R(w)=\frac{G'(w)}{G(w)}=\sum_{n\ge0}(-1)^nc_nw^n
\]

in a disk about zero, and

\[
B_d^{(0)}=(c_{i+j})_{i,j<d},\qquad
B_d^{(1)}=(c_{i+j+1})_{i,j<d}.
\]

**Theorem 1 (one family is sufficient).** Each of the following is equivalent to all zeros of G being negative real:

1. B_d^(0) is positive semidefinite for every d.
2. B_d^(1) is positive semidefinite for every d.

Thus proving both families is not necessary for this particular entire function. Either one alone implies the other. The improvement uses the global entire function and its positive coefficients, in addition to the local moment matrices.

### Proof for the unshifted family

Suppose only B_d^(0) is positive semidefinite for every d. Define L(t^n) = c_n and the polynomial inner product <p,q> = L(conj(p)q), with conjugation on coefficients. The Cauchy–Schwarz argument in the existing GNS proof shows that multiplication by t preserves the null space. Analyticity of R at zero gives |c_n| ≤ C rho^(−n) for any sufficiently small fixed rho > 0. For a fixed polynomial p,

\[
\|T_0^k p\|^2\le C_p\rho^{-2k}.
\]

Repeated Cauchy–Schwarz and symmetry give

\[
\|T_0p\|\le
\|T_0^{2^m}p\|^{1/2^m}\|p\|^{1-1/2^m},
\]

and hence ||T_0p|| ≤ rho^(−1)||p||. It extends to a bounded **self-adjoint** T on the Hilbert completion. At this stage T has not been proved positive; the shifted family has not been assumed. For the class xi of 1,

\[
R(w)=\langle\xi,(I+wT)^{-1}\xi\rangle
\tag{1}
\]

holds near zero by the Neumann series. Since T is self-adjoint, its right side is holomorphic on both the upper and lower half-planes. On each connected half-plane, the analytic identity G' = R_T G follows from its validity on the intersection with the initial disk. A zero of G there would make the order of G' one smaller than the order of R_T G, which is impossible. Thus every zero of G is real. Positive coefficients give G(x) > 0 for x ≥ 0, so all its zeros are negative.

### Proof for the shifted family alone

Suppose only B_d^(1) is positive semidefinite for every d. Apply the same bounded GNS argument to the moment sequence d_n = c_(n+1). It gives a bounded self-adjoint S and a vector eta such that

\[
c_{n+1}=\langle\eta,S^n\eta\rangle.
\]

The local Taylor expansion is now

\[
\boxed{R(w)=c_0-w\langle\eta,(I+wS)^{-1}\eta\rangle.}
\tag{2}
\]

Again the right side is holomorphic on the two half-planes. The same ODE argument excludes nonreal zeros, and the positive coefficients exclude nonnegative real zeros.

If the shifted Hilbert space were zero, (2) would give R = c_0 and G = a_0 exp(c_0 w). Since c_0 = a_1/a_0 > 0, this would have order one, contradicting the established order bound. Thus this degeneracy cannot occur under the present hypotheses. The analogous unshifted degeneracy is excluded by c_0 > 0. No positivity of T or S was assumed in either sufficiency proof.

### Converse and recovery of positivity

If all zeros are negative, genus-zero factorization gives

\[
G(w)=a_0\prod_j(1+\alpha_j w),\qquad
\alpha_j>0,\qquad\sum_j\alpha_j<\infty,
\]

including multiplicities. Hence c_n = sum_j alpha_j^(n+1). Both matrix families are Gram matrices of monomials for positive atomic measures:

\[
d\mu(x)=\sum_j\alpha_j\delta_{\alpha_j}(x),\qquad
d\nu(x)=\sum_j\alpha_j^2\delta_{\alpha_j}(x).
\tag{3}
\]

These measures have compact support because G has a zero-free neighborhood of zero. They coincide with the scalar spectral measures of T and S, respectively: all moments agree, and polynomials are dense in the continuous functions on a compact interval containing both supports. Moment uniqueness therefore identifies the measures. The GNS vectors are cyclic, so T and S are now positive operators. This recovers the missing shifted positivity, or the missing unshifted positivity, **after** the zero argument.

Strict positivity of every a_k makes G nonpolynomial. An entire function of order less than one with only finitely many zeros is a polynomial, by Hadamard factorization. Thus there are infinitely many distinct alpha_j. A nonzero polynomial cannot vanish at all of them, so under the criterion both finite Hankel families are actually positive definite.

## 2. The two exact divided-difference kernels

Let z,w belong to a disk on which G is nonzero, and write t = conjugate(w). Define

\[
\mathcal K_0(z,w)=\frac{zR(z)-tR(t)}{z-t},
\qquad
\mathcal K_1(z,w)=\frac{R(z)-R(t)}{t-z}.
\tag{4}
\]

The quotients have their analytic removable values when z = t. Their Taylor expansions are

\[
\mathcal K_0(z,w)=\sum_{i,j\ge0}
(-1)^{i+j}c_{i+j}z^i\overline w^{\,j},
\]

\[
\mathcal K_1(z,w)=\sum_{i,j\ge0}
(-1)^{i+j}c_{i+j+1}z^i\overline w^{\,j}.
\tag{5}
\]

Consequently positivity of either kernel on all finite point sets in a neighborhood of zero is equivalent to positivity of its corresponding Hankel family. One direction follows from the Gram resolvent formulas below. For the other, derivative evaluation at zero can be obtained by finite differences of point evaluations; taking confluent limits in the positive kernel quadratic forms gives its coefficient matrices. The factors (−1)^i and i! are invertible diagonal congruences and do not change positivity.

After either condition in Theorem 1 is proved, the exact adjoint factors are

\[
v(z)=(I+\overline zT)^{-1}\xi,
\qquad
\mathcal K_0(z,w)=\langle v(z),v(w)\rangle,
\]

\[
\mathcal K_1(z,w)=\langle T^{1/2}v(z),T^{1/2}v(w)\rangle.
\tag{6}
\]

The inner product is conjugate-linear in the first variable; this is why the vector v(z) uses conjugate(z). For a finite point set the column map with these vectors is an actual factor E with kernel matrix E*E. For the Taylor matrices, the factor columns are T^j xi and T^(j+1/2) xi. These constructions are exact, but their Hilbert-space positivity still depends on the all-degree hypothesis. They cannot be used as an independent proof of that hypothesis.

## 3. Removing the logarithmic denominator gives explicit theta kernels

Define the entire two-variable kernels

\[
\mathcal N_0(z,w)
=\frac{zG'(z)G(t)-tG'(t)G(z)}{z-t},
\]

\[
\mathcal N_1(z,w)
=\frac{G'(z)G(t)-G'(t)G(z)}{t-z}.
\tag{7}
\]

Then K_j(z,w) = N_j(z,w)/(G(z)conjugate(G(w))). On finite point sets, this is an invertible diagonal congruence wherever G does not vanish. Thus it preserves inertia. At the origin, multiplication of Taylor jets by G is an invertible triangular transformation because a_0 > 0; the same positivity equivalence holds for every principal coefficient matrix of the numerator kernels.

Write

\[
C(u,z)=\cosh(u\sqrt z),\qquad
C_z(u,z)=\frac{u}{2\sqrt z}\sinh(u\sqrt z),
\]

with the removable entire value at z = 0. The exact arithmetic double integrals are

\[
\boxed{\mathcal N_0(z,w)=\iint\Phi(u)\Phi(v)
\frac{zC_z(u,z)C(v,t)-tC_z(v,t)C(u,z)}{z-t}\,du\,dv,}
\tag{8}
\]

\[
\boxed{\mathcal N_1(z,w)=\iint\Phi(u)\Phi(v)
\frac{C_z(u,z)C(v,t)-C_z(v,t)C(u,z)}{t-z}\,du\,dv.}
\tag{9}
\]

All integrals are over the positive half-line in both variables. The individual displayed integrands need not have removable values at z = t before integration, but their symmetrization in u,v does. Equations (8)–(9) are understood off that diagonal and then by the removable continuation of the **integrated** expressions. Equivalently, replace each integrand by its average with u and v swapped; its numerator is then antisymmetric in z,t and division is entire. Superexponential decay justifies the integrals and all derivatives uniformly on compact parameter sets.

This distinction avoids an incorrect pointwise use of a removable quotient before the u,v symmetrization.

### Polynomial coefficient formulas

These numerator kernels also avoid recursive division by G. Put N = i+j+1. The coefficient of z^i conjugate(w)^j is

\[
[\mathcal N_0]_{ij}
=\sum_{k=0}^{\min(i,j)}(N-2k)a_k a_{N-k},
\tag{10}
\]

\[
[\mathcal N_1]_{ij}
=\sum_{k=0}^{\min(i,j)}
\big[(k+1)a_{k+1}a_{N-k}
-(N-k+1)a_ka_{N-k+1}\big].
\tag{11}
\]

To prove these identities, pair the terms z^m t^n and z^n t^m with m > n in each antisymmetric numerator and divide z^m t^n−z^n t^m by z−t. The geometric sum contributes to coefficient (i,j) precisely for n ≤ min(i,j) and m+n = i+j+1.

For example, the first numerator coefficient matrix for N_0 is

\[
\begin{pmatrix}
a_0a_1&2a_0a_2\\
2a_0a_2&3a_0a_3+a_1a_2
\end{pmatrix}.
\tag{12}
\]

Every individual coefficient in (10) is positive. This does not make the coefficient matrix positive semidefinite; its determinants remain substantive inequalities. Formula (10) is an exact nonrecursive arithmetic target for an adjoint factor.

## 4. The double integral has genuine sign changes

At the first shifted diagonal,

\[
\mathcal N_1(0,0)=G'(0)^2-G(0)G''(0)
=\frac{3M_1^2-M_0M_2}{12},
\]

and the symmetrized double-integral integrand is

\[
\frac{6u^2v^2-u^4-v^4}{24}.
\tag{13}
\]

It is negative when u/v > 1+sqrt(2), or when u/v < sqrt(2)−1. The Gaussian theta density is positive on such open sets. Therefore (9) is not a pointwise positive Gram integral as written. The proved positivity of its total first coefficient comes from a quantitative moment inequality, not pointwise positivity of the density.

There is a simple reason no argument using only a positive cosine density can remove this problem. Take the positive atomic density with mass one at 0 and mass 1/4 at 1. It gives

\[
G_*(w)=1+\tfrac14\cosh\sqrt w,
\]

an entire function of order one-half with every coefficient positive. Its moments yield

\[
c_0=\tfrac1{10},\qquad c_1=-\tfrac1{150},\qquad c_2=-\tfrac1{1500}.
\]

Thus the shifted scalar condition already fails, and the unshifted 2 by 2 determinant is −1/9000. Its nonreal zeros are explicit:

\[
w=\big(\pm\operatorname{arcosh}4+(2k+1)i\pi\big)^2.
\]

Positive smooth densities concentrated near these two atoms preserve the strict negative moment inequality. If desired, add an arbitrarily small everywhere-positive superexponentially decaying density; the moment inequality still fails. Consequently positivity, smoothness, and the decay type of a cosine density do not by themselves supply the required factorization. The special arithmetic structure of the Gaussian theta density must do additional work.

### An unconditional diagonal identity

For x > 0 define the probability distribution

\[
p_k(x)=\frac{a_kx^k}{G(x)}.
\]

Then xR(x) is its mean index and differentiation gives

\[
\mathcal K_0(x,x)=(xR(x))'
=\frac{\operatorname{Var}_x(k)}x>0,
\]

\[
\mathcal K_1(x,x)=-R'(x)
=\frac{\mathbb E_x(k)-\operatorname{Var}_x(k)}{x^2}.
\tag{14}
\]

Thus the unshifted kernel is positive on every positive real diagonal solely from the coefficients. The shifted diagonal asks for a sub-Poisson variance inequality. Neither diagonal fact is a replacement for positivity on all finite point sets or for all coefficient matrices.

**Subsequent established result:** `tex/revised_positive_axis.tex` now proves the shifted diagonal inequality for the actual Gaussian theta function, using the already established strict log-concavity of every consecutive coefficient ratio. The discrete covariance argument gives `Var_x(k)<E_x(k)` for every `x>0`, and the same result for every derivative of `G`. This is still diagonal positivity; the off-diagonal condition remains unproved. The comparison density in `uniform-kernel-investigation.md` satisfies the same diagonal inequalities while failing a two-dimensional Hankel condition.

## 5. What Jensen approximants can and cannot factor

The established approximation is P_d(w) = J_d(w/d)/a_0, with P_d(0) = 1 and P_d converging locally uniformly to G/a_0. If a particular P_d has only negative roots, write

\[
P_d(w)=\prod_{j=1}^d(1+\alpha_{d,j}w),\qquad\alpha_{d,j}>0.
\]

Its logarithmic moments are c_n^(d) = sum_j alpha_(d,j)^(n+1), so exact finite adjoint factors for a k by k corner are the rectangular matrices

\[
(V_{d,k}^{(0)})_{j,i}=\alpha_{d,j}^{,i+1/2},\qquad
(V_{d,k}^{(1)})_{j,i}=\alpha_{d,j}^{,i+1},
\quad0\le i<k.
\tag{15}
\]

Their Gram matrices are precisely the two moment corners for P_d. Repeated roots are included in the rows; they can still cause rank deficiency when the number of distinct roots is smaller than k.

Near zero, logarithmic derivatives of P_d converge to R, so every fixed coefficient and every fixed Hankel corner converges. An **unbounded sequence of degrees** for which P_d is proved hyperbolic would therefore suffice: its finite Gram matrices converge to positive semidefinite corners at every fixed size. Equivalently, Hurwitz applied to that subsequence already confines all zeros of G to the negative axis.

This does not provide free factors from the approximation alone. Hyperbolicity at those arbitrarily large degrees is exactly the extra input. If a polynomial has nonreal roots, inserting square roots of its complex inverse roots into (15) does not yield the required Hermitian Gram matrix; conjugation changes the moments. Numerical root locations without certification also do not establish the hypothesis.

## 6. Determinant-one leading minors and exact finite adjoint factors

A useful algebraic sufficient condition is stronger than an endpoint determinant. Suppose a fixed infinite Hermitian array A has

\[
\det A_d=1\qquad\text{for every leading principal corner }A_d.
\]

Every A_d is positive definite by Sylvester's criterion. Its compatible LDL* factors have all pivots equal to

\[
d_j=\frac{\det A_{j+1}}{\det A_j}=1
\]

(with det A_0 = 1). Thus A_d = L_d L_d* with unit lower-triangular L_d, or A_d = S_d* S_d with unit upper-triangular S_d = L_d*. These are exact finite determinant-one adjoint factors without a homotopy argument.

For an unknown arithmetic corner B_d, however, the corresponding diagonal pivot normalization is valid only after every relevant leading determinant is known positive. Writing Delta_j = det B_j and Delta_0 = 1, the nested diagonal congruence with diagonal entries sqrt(Delta_j/Delta_(j+1)) makes every normalized leading determinant equal to one **if** those square roots are positive real. A negative or zero pivot prevents that construction. Choosing complex roots and omitting the adjoint in the congruence would change the Hermitian form rather than prove its positivity.

Compatible finite triangular factors also do not automatically define a bounded or closed operator on ordinary ell². An infinite operator statement still needs its Hilbert norm, dense domain, and closure estimates. The bounded GNS construction in Theorem 1 supplies such control only under its explicit moment-positivity hypothesis.

## 7. What has advanced and what remains

The uniform task can now be reduced to **one** fixed Hankel family, or equivalently one explicit numerator kernel (10) or (11). The theta double integrals expose the missing sign control and show why a pointwise positive-density factorization is unavailable. The logarithmic kernels have exact conditional adjoint factors; Jensen approximants supply certified finite factors whenever their hyperbolicity is independently proved; and conserved leading determinants would supply compatible determinant-one factors.

None of these facts establishes the required all-degree positivity for the actual Gaussian theta coefficients. A successful next step must prove the relevant cross correlations or all leading minors from those coefficients, rather than define a Hilbert inner product, square root, or pivot normalization that presupposes the result.
