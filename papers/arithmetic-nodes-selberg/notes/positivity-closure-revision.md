# Exact positivity and finite-matrix reduction for the Gaussian completed zeta

Date: 2026-09-17. This note proves an explicit positive cosine-kernel representation and a necessary and sufficient countable family of finite-matrix conditions for the real-zero theorem. It does not prove those matrix conditions in all dimensions. Therefore it supplies a rigorous closure criterion, not a completed critical-line proof.

## 1. A strictly positive cosine kernel

Use the normalizations already established in the review:

\[
 \Theta(t)=\sum_{a,b\in\mathbb Z}e^{-\pi t(a^2+b^2)},\qquad
 \Xi_K(s)=s(s-1)\pi^{-s}\Gamma(s)\zeta_{\mathbb Q(i)}(s),
 \qquad F(z)=\Xi_K(1/2+iz).
\]

Put

\[
 W(u)=e^{u/2}(\Theta(e^u)-1),\qquad u\geq0.
\]

The exact theta identity in the review is

\[
 F(z)=\frac14-\frac{z^2+1/4}{2}\int_0^\infty W(u)\cos(zu)\,du.
\]

Poisson symmetry \(\Theta(t)=t^{-1}\Theta(1/t)\), differentiated at \(t=1\), gives \(\Theta'(1)=-\Theta(1)/2\). Consequently \(W'(0)=-1/2\).

**Theorem 1.** Define

\[
 \boxed{\ \Phi(u)=\frac12\left(W''(u)-\frac14W(u)\right).\ }
\]

Then

\[
 \boxed{\ F(z)=\int_0^\infty\Phi(u)\cos(zu)\,du\quad(z\in\mathbb C),\ }
\]

and \(\Phi(u)>0\) for every real \(u\geq0\). More explicitly, if \(r_2(n)=\#\{(a,b)\in\mathbb Z^2:a^2+b^2=n\}\), then

\[
 \boxed{\ \Phi(u)=\frac{e^{u/2}}2
 \sum_{n\geq1}r_2(n)(\pi n e^u)(\pi n e^u-2)e^{-\pi n e^u}.\ }
\]

**Proof.** All derivatives of \(W\) decay faster than any exponential as \(u\to\infty\). Twice integrating by parts gives

\[
 \int_0^\infty W''(u)\cos(zu)\,du
 =-W'(0)-z^2\int_0^\infty W(u)\cos(zu)\,du.
\]

The boundary contribution \(-W'(0)/2=1/4\) produces exactly the original constant. This proves the representation for every complex \(z\), with absolute convergence and locally uniform domination.

Writing \(t=e^u\), direct differentiation yields

\[
 W''(u)-\frac14W(u)
 =t^{1/2}\left(t^2\Theta''(t)+2t\Theta'(t)\right).
\]

Substitute the differentiated theta series. Each nonzero summand is positive because \(\pi nt\geq\pi>2\), and there are nonzero summands, proving strict positivity. \(\square\)

This positivity is unconditional. The next sections distinguish it from the stronger positivity that would imply the zero theorem.

## 2. Exact positive Taylor coefficients and growth

Define the moments

\[
 \mu_n=\int_0^\infty\Phi(u)u^{2n}\,du>0,
 \qquad a_n=\frac{\mu_n}{(2n)!}.
\]

Termwise integration gives

\[
 F(z)=\sum_{n\geq0}(-1)^na_nz^{2n}.
\]

The notation \(G(w)=F(i\sqrt w)\) means the following single-valued entire function, independent of the square-root branch:

\[
 \boxed{\ G(w)=\sum_{n\geq0}a_nw^n,\qquad F(z)=G(-z^2).\ }
\]

All coefficients of \(G\) are strictly positive, so \(G(w)>0\) for real \(w\geq0\). In particular, \(G(0)=F(0)>0\).

For direct numerical evaluation without differentiating theta, let

\[
 M_n=\int_0^\infty W(u)u^{2n}\,du.
\]

Integration by parts also gives the exact identities

\[
 a_0=\frac14-\frac18M_0,
 \qquad
 \boxed{\ a_n=\frac{M_{n-1}}{2(2n-2)!}-\frac{M_n}{8(2n)!},
 \quad n\geq1.\ }
\]

The positive-kernel formula proves that these differences are positive; positivity need not be inferred from subtraction of approximate numbers.

**Growth bound.** For an absolute constant \(C\),

\[
 0<\Phi(u)\leq C e^{5u/2}e^{-\pi e^u},\qquad u\geq0.
\]

Indeed, discard the negative term in \((\pi nt)(\pi nt-2)\), and use

\[
 \sum_{n\geq1}r_2(n)n^2e^{-\pi nt}
 \leq e^{-\pi t}\sum_{n\geq1}r_2(n)n^2e^{-\pi(n-1)},\quad t\geq1.
\]

The final sum converges. Therefore for \(|z|\leq R\),

\[
 |F(z)|\leq C\int_1^\infty t^{R+3/2}e^{-\pi t}\,dt
 \leq C\pi^{-R-5/2}\Gamma(R+5/2).
\]

It follows that \(\log\max_{|z|\leq R}|F(z)|=O(R\log(R+2))\), and

\[
 \log\max_{|w|\leq R}|G(w)|=O(\sqrt R\log(R+2)).
\]

Thus \(G\) has entire-function order at most \(1/2<1\). This growth estimate is needed in the reverse implication of the next theorem; coefficient positivity by itself does not suffice.

## 3. An exact Jensen-polynomial criterion

For each integer \(d\geq1\), define

\[
 \boxed{\ J_d(x)=\sum_{j=0}^d(d)_j a_jx^j
 =\sum_{j=0}^d\binom dj\gamma_jx^j,
 \qquad\gamma_j=j!a_j,\qquad(d)_j=\frac{d!}{(d-j)!}.\ }
\]

Each \(J_d\) has degree exactly \(d\), positive constant term, and strictly positive coefficients.

**Theorem 2.** The following statements are equivalent:

1. Every zero of \(F\) is real.
2. Every zero of \(G\) is negative real.
3. Every \(J_d\), for every integer \(d\geq1\), has only real zeros.

In item 3 the zeros must all be negative. The family has no shift parameter; checking all degrees of this one family suffices.

**Proof.** The identity \(F(z)=G(-z^2)\), together with \(G(0)>0\), gives the equivalence of 1 and 2.

Assume 3. Since \((d)_j/d^j\in[0,1]\) and tends to 1 for each fixed \(j\), the convergent majorant \(\sum a_jR^j\) proves

\[
 J_d(w/d)\longrightarrow G(w)
\]

locally uniformly on \(\mathbb C\). Every zero of the approximating polynomial is negative because its coefficients are positive. Hurwitz's theorem on \(\mathbb C\setminus(-\infty,0]\) implies that \(G\) is zero-free there: the alternative of an identically zero limit is excluded by \(G(0)>0\). The origin is not a zero. Thus 2 follows.

Conversely, assume 2. The growth bound in Section 2 permits the genus-zero Hadamard factorization

\[
 G(w)=a_0\prod_k\left(1+\frac w{\alpha_k}\right),
 \qquad \alpha_k>0,\qquad\sum_k\alpha_k^{-1}<\infty.
\]

There is no nonconstant exponential factor because the order is less than one. Finite partial products \(Q_N\) converge locally uniformly to \(G\).

For completeness, the finite-polynomial preservation step is elementary. If a real polynomial \(P\) has only nonpositive real zeros, then so does \(P+cP'\) for \(c>0\). A nonreal zero would imply

\[
 \frac{P'(z)}{P(z)}=\sum_r\frac1{z-r}=-\frac1c,
\]

which is impossible: the imaginary part of the sum is
\(-\operatorname{Im}z\sum_r|z-r|^{-2}\neq0\). Positivity of the coefficients rules out positive real zeros. Repeated roots cause no difficulty.

Consequently \(Q_N(D)t^d\), where \(D=d/dt\), has only nonpositive real zeros: apply the factors \(1+D/\alpha_k\) to \(t^d\). Reversing this polynomial gives

\[
 t^d\left[Q_N(D)x^d\right]_{x=1/t}
 =\sum_{j=0}^d(d)_j[w^j]Q_N(w)\,t^j,
\]

which has only negative real zeros after omitting any zero roots removed by reversal. Once \(N\geq d\), its degree is exactly \(d\). Coefficient convergence and continuity of polynomial roots imply that the limit \(J_d\) has only real zeros. Its positive coefficients and constant term force them to be negative. This proves 3. \(\square\)

This is a specialized, self-contained version of the Jensen–Pólya criterion. The primary paper by [Griffin, Ono, Rolen, and Zagier, *Jensen polynomials for the Riemann zeta function and other sequences* (2019), introduction](https://uva.theopenscholar.com/files/ken-ono/files/1902572116.full__8.pdf) gives the standard normalization and explicitly explains why the shift-zero family over all degrees suffices. Its results for the Riemann zeta function do not automatically prove the Gaussian-field conditions above.

## 4. An equivalent finite-matrix positivity target

Normalize \(J_d\) to a monic polynomial:

\[
 P_d(x)=\frac{J_d(x)}{d!a_d}
 =x^d+b_1x^{d-1}+\cdots+b_d,
 \qquad
 \boxed{\ b_k=\frac{a_{d-k}}{k!a_d}.\ }
\]

Define real numbers \(s_0,s_1,\ldots,s_{2d-2}\) from these coefficients, using Newton's identities. Set \(s_0=d\). For \(1\leq k\leq d\),

\[
 s_k+b_1s_{k-1}+\cdots+b_{k-1}s_1+kb_k=0.
\]

For \(k>d\),

\[
 s_k+b_1s_{k-1}+\cdots+b_ds_{k-d}=0.
\]

Only the values up to \(2d-2\) need to be computed. Define the real symmetric Hermite matrix

\[
 \boxed{\ \mathcal H_d=(s_{i+j})_{0\leq i,j<d}.\ }
\]

This is an explicit finite matrix constructed from theta moments. Its definition does not use known or conjectured zeta zeros.

**Theorem 3.** For each \(d\), \(\mathcal H_d\) is positive semidefinite if and only if \(J_d\) has only real zeros. Therefore

\[
 \boxed{\ F\text{ has only real zeros}
 \iff \mathcal H_d\succeq0\text{ for every integer }d\geq1.\ }
\]

**Proof.** Let \(r_1,\ldots,r_d\) be the polynomial roots counted with multiplicity. Newton's identities give \(s_k=\sum_\ell r_\ell^k\). For any real polynomial \(p(x)=\sum_{i=0}^{d-1}v_ix^i\),

\[
 v^{\mathsf T}\mathcal H_dv=\sum_{\ell=1}^dp(r_\ell)^2.
\]

If all roots are real, the right side is nonnegative.

If there is a nonreal conjugate pair \(r,\bar r\), interpolate a polynomial \(p\) of degree less than the number of distinct roots with values \(i,-i\) at this pair and zero at all other distinct roots. The interpolation data respect complex conjugation, so uniqueness implies that \(p\) has real coefficients. Its degree is less than \(d\). The two roots have the same multiplicity \(m\), and the resulting quadratic form is \(-2m<0\). Hence the matrix is not positive semidefinite. \(\square\)

Repeated real roots are allowed: the matrix can be singular. Its rank in the real-root case is the number of distinct roots. Thus positive definiteness is unnecessarily strong; semidefiniteness is the exact condition.

## 5. Why ordinary kernel positivity does not close the proof

The positive measure \(\Phi(u)\,du\) automatically gives positive Hankel moment matrices

\[
 \mathcal M_d=(\mu_{i+j})_{0\leq i,j<d},\qquad
 v^{\mathsf T}\mathcal M_dv
 =\int_0^\infty\Phi(u)\left(\sum_iv_i u^{2i}\right)^2du\geq0.
\]

These are different matrices from \(\mathcal H_d\). In particular, the first nontrivial Jensen condition is

\[
 J_2(x)=a_0+2a_1x+2a_2x^2,
 \qquad
 J_2\text{ real-rooted}
 \iff a_1^2\geq2a_0a_2
 \iff \boxed{\ \mu_0\mu_2\leq3\mu_1^2.\ }
\]

By contrast, ordinary moment positivity/Cauchy–Schwarz yields

\[
 \mu_0\mu_2\geq\mu_1^2.
\]

The latter bound does not imply the former. More generally, the degree-two shifted Jensen/Turán inequalities would require

\[
 \frac{\mu_{n-1}\mu_{n+1}}{\mu_n^2}
 \leq\frac{2n+1}{2n-1},\qquad n\geq1,
\]

whereas automatic moment log-convexity only gives the lower bound 1. Even proving every such degree-two inequality would not establish all higher-degree Hermite conditions.

There is a completely explicit counterexample to the general inference from positive cosine kernels to real zeros. Take the positive measure

\[
 d\nu(u)=\delta_0+\frac14\delta_1.
\]

Its cosine transform is the even entire function

\[
 F_*(z)=1+\frac14\cos z.
\]

It is strictly positive on the real axis but has nonreal zeros at

\[
 z=(2k+1)\pi\pm i\operatorname{arcosh}4.
\]

It has order one, and \(G_*(w)=F_*(i\sqrt w)\) has order one-half and strictly positive Taylor coefficients. Its moments are \(\mu_0=5/4\) and \(\mu_n=1/4\) for \(n\geq1\), so

\[
 \mu_0\mu_2=\frac5{16}>\frac3{16}=3\mu_1^2.
\]

Thus even the degree-two Jensen condition fails, although all ordinary moment matrices are positive semidefinite. This example diagnoses an insufficient implication; it is not a counterexample to any claim about the actual Gaussian theta kernel.

If smoothness is desired, take an even nonnegative smooth compactly supported function \(\eta\), and convolve it on the real line with \(\delta_0+(\delta_1+\delta_{-1})/8\). The resulting even nonnegative smooth kernel has Fourier transform \(\widehat\eta(z)(1+\cos z/4)\), so the same nonreal zeros remain. Smoothness and positivity alone still do not imply the required conclusion.

## 6. What a corrected paper can assert

The positive theta kernel, its moment coefficients, growth bound, Jensen criterion, and Hermite-matrix equivalence are proved above. They turn the closure obligation into a concrete family of finite matrices that can be generated from the exact arithmetic theta function.

A completed proof would still need a uniform mathematical argument that \(\mathcal H_d\succeq0\) for every \(d\), or an equivalent all-degree real-root theorem. Checking finitely many matrices, obtaining floating-point positive eigenvalues, or proving eventual positivity for each fixed shifted degree would not supply that universal statement. Interval arithmetic could certify individual finite checks but would not by itself establish all dimensions.

The corrected claim is therefore an exact necessary and sufficient reduction, together with unconditional positive-kernel results. The critical-line theorem remains unproved unless the all-degree condition is established independently.
