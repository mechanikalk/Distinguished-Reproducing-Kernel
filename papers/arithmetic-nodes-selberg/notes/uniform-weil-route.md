# Uniform Weil positivity: a fixed-support operator, useful estimates, and obstructions

Date: 2026-09-17. This note proves several unconditional statements about the arithmetic quadratic form. It does **not** prove its nonnegativity for every compactly supported test. The final section incorporates determinant-one transfer operators without identifying their determinant with a Gram determinant or a characteristic determinant.

## 1. The form and conventions

Use the explicit formula established in `explicit-formula-revision.md`. For phi in C_c^infinity(R), set

\[
G_\phi(r)=\int\phi(u)e^{iru}\,du,\quad
C_\phi(v)=\int\phi(u)\overline{\phi(u-v)}\,du,\quad
M_\pm(\phi)=\int\phi(u)e^{\pm u/2}\,du.
\]

Write

\[
V(r)=\operatorname{Re}\psi(1/2+ir)-\log\pi,
\quad \ell_{\pi,m}=m\log N(\pi),
\quad b_{\pi,m}=\log N(\pi)N(\pi)^{-m/2}>0.
\]

Then

\[
Q_K(\phi)=B(\phi)+A(\phi)-P(\phi),
\tag{1}
\]

where

\[
B(\phi)=2\operatorname{Re}(M_-\overline{M_+}),\quad
A(\phi)=\frac1\pi\int |G_\phi(r)|^2V(r)\,dr,
\]

\[
P(\phi)=2\sum_{[\pi],m\ge1}b_{\pi,m}
\operatorname{Re}C_\phi(\ell_{\pi,m}).
\]

The prime sum is finite for each compact support. Its signs are important: P need not be nonnegative for a general complex test, and B is a cross product, not a squared norm.

The ordinary digamma estimates give

\[
V(r)=\log|r|-\log\pi+O(|r|^{-2})\quad(|r|\to\infty),
\tag{2}
\]

\[
V(0)=-\gamma-2\log2-\log\pi<0.
\tag{3}
\]

In particular, V(r) minus log(2+|r|) is bounded on the real line. The constants and the leading coefficient in (2) agree with the degree-two Gaussian completion, not the degree-one Riemann completion. The special-function formulas were checked against [DLMF 5.11.2](https://dlmf.nist.gov/5.11.E2) and [DLMF 5.4](https://dlmf.nist.gov/5.4).

## 2. A genuine self-adjoint operator on each support interval

**Theorem 1.** For every R > 0, the restriction of Q_K to C_c^infinity(−R,R) closes to a densely defined, semibounded Hermitian form on L²(−R,R). Its associated self-adjoint operator W_R has compact resolvent. In particular, it has only finitely many negative eigenvalues, counted with multiplicity.

This statement is unconditional: W_R may or may not have negative eigenvalues. Proving it has none for **every** R is still the missing universal positivity assertion.

### Construction and proof

Let E_R extend a function on (−R,R) by zero to the real line, and let U be the unitary Fourier transform U f = G_f/sqrt(2 pi). Define

\[
\|f\|_{\log}^2=
\int_{\mathbb R}\log(2+|r|)|U E_R f(r)|^2\,dr,
\]

and let D_R be the closure of C_c^infinity(−R,R) in this norm. Since log(2+|r|) is bounded below by log 2, this is a Hilbert form domain embedded continuously and densely in L²(−R,R). No boundary-domain convention is being left implicit: D_R is the stated closure of the test functions.

By (2), the archimedean form

\[
a_R[f]=2\int V(r)|U E_R f(r)|^2\,dr
\]

is a closed semibounded form on D_R. More precisely, choose a finite constant

\[
c_* = \sup_{r\in\mathbb R}\{\log(2+|r|)-V(r)\}.
\]

Then a_R[f] ≥ 2||f||_log² − 2c_*||f||₂², and an analogous upper estimate follows from the other bounded difference.

For a real shift ell let

\[
K_{\ell,R}f(u)=E_Rf(u-\ell),\qquad -R<u<R.
\]

It is a bounded contraction, K_(ell,R)* = K_(−ell,R), and it vanishes when |ell| ≥ 2R up to null endpoint sets. The prime part is represented by the finite bounded self-adjoint sum

\[
p_R=\sum_{\ell_{\pi,m}\le2R}b_{\pi,m}
(K_{\ell_{\pi,m},R}+K_{-\ell_{\pi,m},R}).
\]

It satisfies

\[
\|p_R\|\le2\sum_{\ell_{\pi,m}\le2R}b_{\pi,m},
\qquad P(f)=\langle f,p_Rf\rangle.
\]

Hilbert inner products are conjugate-linear in the first variable. Define v_±(u) = exp(±u/2) on (−R,R). The pole contribution is the bounded self-adjoint operator of rank at most two

\[
b_R=|v_+\rangle\langle v_-|+|v_-\rangle\langle v_+|,
\]

and B(f) = <f,b_R f>. Since ||v_±||₂² = 2 sinh R,

\[
\|b_R\|\le4\sinh R.
\]

Thus the closed form of W_R is precisely

\[
q_R[f]=a_R[f]+\langle f,(b_R-p_R)f\rangle,
\quad f\in D_R.
\tag{4}
\]

The representation theorem for closed semibounded forms supplies the unique self-adjoint operator W_R. On test functions, (4) is exactly (1). Its operator domain can be stated without a symbolic pseudo-differential shortcut:

\[
\operatorname{Dom}(W_R)=\{f\in D_R:\text{ there is }h\in L^2(-R,R)
\text{ with }q_R(g,f)=\langle g,h\rangle\text{ for every }g\in D_R\},
\]

and W_R f = h.

The embedding D_R into L² is compact. Indeed, a bounded logarithmic form norm gives the uniform Fourier-tail estimate

\[
\int_{|r|>M}|U E_R f(r)|^2\,dr
\le\frac{\|f\|_{\log}^2}{\log(2+M)}.
\]

The same functions all have spatial support in [−R,R]. Splitting the Fourier integral for the translation difference into |r| ≤ M and its complement shows uniform translation continuity in L²: the first part is bounded by M²t²||f||₂² and the second by four times the tail above. The Kolmogorov–Riesz compactness criterion now applies. Bounded perturbation does not change the form-domain norm up to equivalence after a fixed positive shift; therefore W_R has compact resolvent. Semiboundedness and compact resolvent imply only finitely many eigenvalues below zero.

An explicit lower estimate proved along the way is

\[
\boxed{Q_K(f)\ge2\|f\|_{\log}^2-C_R\|f\|_2^2,}
\tag{5}
\]

\[
C_R=2c_*+2\sum_{\ell_{\pi,m}\le2R}b_{\pi,m}+4\sinh R.
\]

The constant is support-dependent. Replacing it by an unproved favorable constant independent of R would discard the principal remaining difficulty.

### Exact spectral reduction

Let mu_1(R) be the lowest eigenvalue of W_R. Because test functions are a form core,

\[
\mu_1(R)=\inf_{0\ne f\in C_c^\infty(-R,R)}
\frac{Q_K(f)}{\|f\|_2^2}.
\]

For R' > R the smaller test space embeds in the larger one, so mu_1(R') ≤ mu_1(R). Universal Weil positivity is equivalent to mu_1(R) ≥ 0 for every R > 0. The new analytic content here is that each support problem is a defined compact-resolvent eigenvalue problem with only finitely many possible negative directions, rather than an unspecified infinite matrix.

## 3. A useful unconditional positive regime: high modulation of any fixed test

**Theorem 2.** Fix a nonzero phi in C_c^infinity(R), and put phi_T(u) = exp(iTu)phi(u). As |T| tends to infinity,

\[
\boxed{\begin{aligned}
Q_K(\phi_T)={}&2\log(|T|/\pi)\|\phi\|_2^2\\
&-2\sum_{[\pi],m}b_{\pi,m}
\operatorname{Re}\big(e^{iT\ell_{\pi,m}}C_\phi(\ell_{\pi,m})\big)+o(1).
\end{aligned}}
\tag{6}
\]

The sum is the fixed finite packet visible to the support of phi. Consequently Q_K(phi_T) > 0 for all sufficiently large |T|, where the threshold depends on phi.

**Proof.** The transforms are G_(phi_T)(r) = G_phi(r+T), and
C_(phi_T)(ell) = exp(iTell)C_phi(ell). The two exponential moments are Fourier transforms of fixed compactly supported smooth functions evaluated at T, so B(phi_T) tends to zero faster than every inverse power of |T|. In the gamma term, change variables to obtain

\[
A(\phi_T)=\frac1\pi\int|G_\phi(v)|^2V(v-T)\,dv.
\]

On |v| ≤ sqrt(|T|), (2) gives V(v−T) = log(|T|)−log pi + o(1) uniformly. On the complementary region, rapid decay of G_phi and the bound |V(v−T)| ≤ C + log(2+|v|+|T|) make the integral error tend to zero. Parseval gives integral |G_phi|² = 2 pi||phi||₂², proving the coefficient 2 in (6).

This proves positivity for an unbounded family of tests without RH. It is not uniform over test shape or support. It also proves that Q_K admits no universal upper estimate Q_K(phi) ≤ C||phi||₂²: the normalized modulations of any one nonzero test make that quotient tend to infinity.

## 4. Archimedean domination of the prime form fails without the pole correction

**Theorem 3.** There are nonnegative real compactly supported tests f_L with ||f_L||₂ = 1 such that A(f_L) stays bounded and tends to a strictly negative constant, whereas P(f_L) tends to +infinity. Therefore no bound

\[
P(f)\le C\big(|A(f)|+\|f\|_2^2\big)
\]

can hold with one C for all supports. In particular, a proof that the gamma multiplier alone dominates all prime translations cannot work.

**Proof.** Fix a nonnegative real f in C_c^infinity with norm one, and take f_L(u) = L^(−1/2)f(u/L). Its Fourier transform is sqrt(L)G_f(Lr), so

\[
A(f_L)=\frac1\pi\int|G_f(v)|^2V(v/L)\,dv
\longrightarrow 2V(0)<0.
\]

The limit follows by dominated convergence, using (2) and rapid Fourier decay. The autocorrelation is C_(f_L)(u) = C_f(u/L), is everywhere nonnegative, and is at least some c > 0 whenever |u| ≤ delta L, for suitable delta > 0, because C_f(0) = 1.

For every rational prime p, choose one Gaussian prime ideal above it. Its norm is p or p², so its first-power logarithmic length is at most 2 log p, and its coefficient log N/sqrt(N) is at least log p/p. Thus

\[
P(f_L)\ge2c\sum_{p\le\exp(\delta L/2)}\frac{\log p}{p}
\longrightarrow\infty.
\]

The final divergence follows already from Euler's divergence of sum_p 1/p; no prime number theorem or hypothesis on zeros is used. This proves the claim.

The full form Q_K also contains B(f_L). That term cannot be omitted from a uniform positivity argument. The theorem does not say that the full Q_K becomes negative: it shows that a proposed termwise domination has discarded an essential contribution.

## 5. No support-independent positive L² gap, even after killing both pole moments

**Theorem 4.** There is a sequence phi_j in C_c^infinity(R) such that

\[
\|\phi_j\|_2=1,\qquad M_+(\phi_j)=M_-(\phi_j)=0,
\qquad |Q_K(\phi_j)|\longrightarrow0.
\tag{7}
\]

This is unconditional. Consequently no positive constant c can satisfy Q_K(phi) ≥ c||phi||₂² on all supports, even on the subspace annihilating both pole moments. A successful factorization must permit arbitrarily small quadratic-form values on normalized tests.

### Step 1: an elementary zero-free disk

The established theta formula is

\[
F(z)=\frac14-\frac{z^2+1/4}{2}
\int_1^\infty(\Theta(t)-1)t^{-1/2}\cos(z\log t)\,dt.
\]

For t ≥ 1, Theta(t)−1 < 5 exp(−pi t), as proved in the companion note. For |z| ≤ 1, |cos(z log t)| ≤ t and |z²+1/4|/2 ≤ 5/8. Hence

\[
\int_1^\infty(\Theta(t)-1)t^{-1/2}|\cos(z\log t)|\,dt
<5\int_1^\infty t e^{-\pi t}\,dt
\]

\[
=5e^{-\pi}(\pi^{-1}+\pi^{-2})<\frac19,
\]

using pi > 3 and exp(−pi) < 1/20. It follows that

\[
|F(z)-1/4|<5/72<1/4\qquad(|z|\le1).
\tag{8}
\]

Thus F has no zeros in this disk. Every zero lambda also satisfies |Im lambda| ≤ 1/2. Combining these facts gives

\[
\operatorname{Re}(\lambda^2)
=|\lambda|^2-2(\operatorname{Im}\lambda)^2
\ge\tfrac12|\lambda|^2>\tfrac12.
\tag{9}
\]

This controls the Gaussian tests at hypothetical off-line zeros as well as at real zeros.

### Step 2: Gaussian approximate null vectors with exact pole cancellation

Let

\[
f_L(u)=\pi^{-1/4}L^{-1/2}e^{-u^2/(2L^2)},\qquad
b_L=(\partial_u^2-1/4)f_L.
\]

The Gaussian f_L has L² norm one. Integration by parts gives M_±(b_L) = 0. Its Fourier transform and norm are explicit:

\[
G_{b_L}(z)=-(z^2+1/4)\sqrt2\,\pi^{1/4}L^{1/2}e^{-L^2z^2/2},
\]

\[
\|b_L\|_2^2=\frac1{16}+\frac1{4L^2}+\frac3{4L^4}.
\tag{10}
\]

Apply the zero-side formula to this Gaussian by the compact approximation justified in Step 3. It gives the absolutely convergent expression

\[
Q_K(b_L)=2\sqrt\pi L\sum_\lambda
m_\lambda(\lambda^2+1/4)^2e^{-L^2\lambda^2}.
\tag{11}
\]

This formula is used only to bound Q, not to assume that its individual terms are nonnegative. By (9), the zero-count estimate N_F(T) = O(T log(T+2)), and L ≥ 1,

\[
|Q_K(b_L)|\le C L e^{-L^2/4}.
\tag{12}
\]

For clarity, bound the polynomial factor by a constant times 1+|lambda|^4 and use

\[
e^{-L^2|\lambda|^2/2}
\le e^{-L^2/4}e^{-|\lambda|^2/4}
\quad(L\ge1,\ |\lambda|>1).
\]

The remaining zero sum is finite and independent of L. Formula (10) keeps the norm bounded away from zero, so normalization does not affect convergence to zero.

### Step 3: return to compactly supported tests

Fix a smooth cutoff chi equal to one near zero and of compact support. For each fixed L put

\[
b_{L,A}=(\partial_u^2-1/4)[\chi(u/A)f_L(u)].
\]

These are compactly supported smooth functions and satisfy M_±(b_(L,A)) = 0 exactly, by integration by parts. As A tends to infinity, they converge to b_L in L² and in every seminorm formed from finitely many derivatives with the weight exp(|u|/2)(1+|u|)^k. Gaussian decay proves these assertions directly.

Those seminorms imply that their Fourier transforms converge rapidly and uniformly on the full strip |Im z| ≤ 1/2: integrate by parts against exp(izu), bounding derivatives of exp(−yu) times the difference uniformly for |y| ≤ 1/2. The zero-count estimate then shows convergence of the quadratic zero sum. Applying the already proved explicit formula to each compact test establishes (11) as the limit and gives Q_K(b_(L,A)) → Q_K(b_L).

Choose A = A(L) sufficiently large that both the norm error and Q error are less than 1/L, and normalize b_(L,A(L)). Equations (10)–(12) prove (7). At no point were off-line zeros excluded by assumption.

### Consequence for the fixed-support eigenvalues

The sequence in (7), together with the variational characterization, gives

\[
\inf_{R>0}\mu_1(R)\le0.
\]

If universal Weil positivity is eventually proved, this infimum must equal zero. Thus a strategy demanding a support-independent strictly positive spectral gap asks for a statement stronger than the desired theorem and in fact false. A nonnegative, noncoercive limiting factorization remains possible.

## 6. Determinant-one transfers are compatible, but do not prove the form inequality

The user's determinant-one condition naturally applies to a specified transfer or symmetry representation. For example, for a > 1 define the entire two-dimensional transfer

\[
D_s(a)=\begin{pmatrix}
a^{s-1/2}&0\\0&a^{1/2-s}
\end{pmatrix}.
\]

Then D_s(a)D_s(b) = D_s(ab) and det D_s(a) = 1 for **every** complex s. Write delta = Re s−1/2. Its singular values are a^delta and a^(−delta), and

\[
\|D_s(a)\|=a^{|\delta|},\qquad
\operatorname{Tr}(D_s(a)^*D_s(a))-2
=4\sinh^2(\delta\log a).
\tag{13}
\]

It is unitary, or contractive in the ordinary positive Hermitian norm, exactly when delta = 0. Away from that line, the Hermitian matrix I−D_s(a)*D_s(a) has one positive and one negative eigenvalue. Therefore its trace is negative, despite det D_s(a) = 1.

More generally, a finite square matrix of determinant of modulus one which is contractive must be unitary: all singular values are at most one and their product is one, so all equal one. This proves a valid conditional statement. It does not prove contractivity from determinant one. Nor does the location of the unitary parameters show that zeta zeros are parameters of this transfer.

This distinction agrees with the final contractivity obligation explicitly retained in the local manuscript `papers/riemann-hypothesis/tex/main-zeta-gamma-determinant-one-coercivity.tex`. Its determinant-one computation and a proposed positive compression estimate are separate mathematical statements.

For the present Q route, an admissible geometric proof would construct a map from test functions to a transfer/compression system and prove its norm defect equals Q_K **including all terms of (1)**. Establishing det D = 1 in that system fixes a volume normalization; the positivity or contractivity of the relevant compressed map still requires proof. The unbounded-support obstructions above remain valid under that normalization.

A transfer determinant must also remain distinct from the following two objects:

- A finite test Gram matrix (mathfrak Q(phi_i,phi_j)) depends on the test vectors. Replacing every vector by t phi_i multiplies its determinant by |t|^(2d). Its determinant cannot be identically one for all test lists without an additional, explicitly stated normalization. Even a Hermitian matrix of determinant one need not be positive: diag(−1,−1,1) is an elementary counterexample. No normalization of an unknown indefinite matrix has been performed here.
- A characteristic determinant whose zeros encode the spectrum cannot be identically one if it is to encode zeta zeros. Determinant one of a transfer matrix is entirely compatible with a nonconstant characteristic determinant det(I−uD). These are different functions.

If the user intends a different object by the determinant-one condition, that object and its domain must be specified before changing the form or the operator. None of the estimates in this note silently changes the arithmetic normalization to force a determinant value.

## 7. What remains after these results

We now have a rigorously defined family W_R, a compact-resolvent reduction on every support interval, unconditional positivity under sufficiently high modulation of each fixed test, and sharp exclusions of two overly strong strategies: gamma-only domination and a support-independent positive L² gap.

The unresolved question is whether the finitely many potentially negative directions of W_R are absent for every R, with the pole term and the prime packet controlled together. Determinant-one transfer composition alone does not settle that question. A factorization Q_K(phi) = ||J phi||² would need to be noncoercive in the L² topology and unbounded above; Theorems 2 and 4 prove those necessary features rather than assuming them.
