# Gaussian explicit formula and an exact positivity target for the revision

Date: 2026-09-17. The explicit formula and the equivalence theorem below are proved statements. The universal positivity assertion appearing in that equivalence is **not proved here**. It is a precise replacement for the unsupported compact-duality step, not a claim that the zero theorem has been closed.

## 1. Conventions and analytic input

Let K = Q(i), and set

\[
\Lambda_K(s)=\pi^{-s}\Gamma(s)\zeta_K(s),\qquad
\Xi_K(s)=s(s-1)\Lambda_K(s),\qquad
F(z)=\Xi_K(1/2+iz).
\]

The Gaussian theta identity proved in the companion manuscript gives an entire Xi_K, with Xi_K(s) = Xi_K(1−s), Xi_K(conj s) = conj Xi_K(s), and Xi_K(0) = Xi_K(1) = 1/4. Thus Lambda_K has simple poles at 0 and 1. The Euler product and the functional equation place all zeros of Xi_K in the closed strip 0 ≤ Re s ≤ 1. Boundary zero-freeness is not needed in the argument below. The corresponding zeros

\[
\lambda_\rho=\frac{\rho-1/2}{i}
\]

of F lie in |Im lambda| ≤ 1/2. They are **not assumed real**. Every zero is counted with its analytic multiplicity.

The theta representation bounds the maximum modulus by exp(O(R log(R+2))) on |s| ≤ R: for example, bound the decaying theta term by C exp(−pi t), and bound t^(s−1) and t^(−s) by t^(R+1) on t ≥ 1. The resulting integral is bounded by a gamma integral. Jensen's formula, centered at a point where Xi_K is nonzero, consequently gives

\[
N_F(R)=\#\{\lambda:F(\lambda)=0,\ |\lambda|\le R\}
=O(R\log(R+2)).
\]

It follows that the genus-one Hadamard product and its logarithmic derivative are available, and that sums over zeros of any function rapidly decreasing in a horizontal strip converge absolutely. These analytic inputs follow from the established theta identity and standard entire-function theorems; none assumes RH.

Throughout this note, choose **any** g in C_c^infinity(R), possibly complex-valued, and put

\[
h(z)=\int_{\mathbb R}g(u)e^{izu}\,du,\qquad
g(u)=\frac1{2\pi}\int_{\mathbb R}h(r)e^{-iru}\,dr.
\]

Then h is entire and decreases faster than every inverse power of |Re z| in each fixed horizontal strip. This test class is convenient because the prime-power side below is a finite sum. No evenness assumption is needed.

## 2. Exact Gaussian explicit formula

**Theorem 1.** With the conventions above and psi = Gamma'/Gamma,

\[
\boxed{\begin{aligned}
\sum_\rho h(\lambda_\rho)
={}&h(i/2)+h(-i/2)\\
&+\frac1\pi\int_{\mathbb R}
h(r)\big(\operatorname{Re}\psi(1/2+ir)-\log\pi\big)\,dr\\
&-\sum_{[\pi]}\sum_{m\ge1}
\frac{\log N(\pi)}{N(\pi)^{m/2}}
\big[g(m\log N(\pi))+g(-m\log N(\pi))\big].
\end{aligned}}
\tag{EF}
\]

The zero sum is over every nontrivial zero, including hypothetical off-line zeros. It converges absolutely. The sum over Gaussian prime classes and positive m is finite for each chosen g, and the gamma integral is absolutely convergent.

For even h, equivalently even g, the pole contribution is 2h(i/2), and the last line is −2 times the sum involving g(m log N(pi)). Formula (EF) is a Gaussian Dedekind-zeta version of the Guinand–Weil explicit formula, with the normalization appropriate to the manuscript.

### Proof, including the signs and factors

Define

\[
\Phi(s)=h((s-1/2)/i),\qquad
W(s)=\frac{\Lambda_K'}{\Lambda_K}(s).
\]

Fix c > 1. Integrate W(s)Phi(s) around the rectangle with vertical sides Re s = c and Re s = 1−c. At a zero rho the residue is its multiplicity times Phi(rho). At 0 and 1 the residues of W are −1, giving −Phi(0)−Phi(1). The functional equation gives W(1−s) = −W(s). Reversing orientation on the left vertical side therefore yields

\[
\sum_\rho\Phi(\rho)-\Phi(0)-\Phi(1)
=\frac1{2\pi i}\int_{(c)}
W(s)\big[\Phi(s)+\Phi(1-s)\big],ds.
\tag{1}
\]

Here is a way to justify the horizontal-side limit without making a zero-separation assumption. The Hadamard logarithmic derivative and the zero-count bound above imply a polynomial bound on W(s) along a sequence of horizontal edges. In each interval [n,n+1], exclude intervals of radius n^(−3) around the imaginary parts of zeros with modulus at most a fixed multiple of n. Their total excluded length is O(log n/n²), so an admissible height exists. Along the bounded-width horizontal edge at this height, the finitely many nearby terms in the Hadamard derivative contribute O(n^4 log n); the paired tails contribute a smaller bound by the convergence of the sum of |rho|^(−2). The rapid decay of Phi on the fixed vertical strip makes both horizontal integrals tend to zero. Absolute convergence of the zero sum then gives (1), independent of this chosen sequence.

On Re s = c the Euler product gives the absolutely convergent identity

\[
W(s)=-\log\pi+\psi(s)
-\sum_{[\pi]}\sum_{m\ge1}\log N(\pi)N(\pi)^{-ms}.
\tag{2}
\]

The gamma part of (1) can be shifted to Re s = 1/2, since psi has no poles between these lines. At s = 1/2 + ir, Phi(s) = h(r) and Phi(1−s) = h(−r). Thus it is

\[
\frac1{2\pi}\int_{\mathbb R}
[-\log\pi+\psi(1/2+ir)]\,[h(r)+h(-r)],dr.
\]

Changing r to −r in its second part, and using conjugation of psi, gives precisely

\[
\frac1\pi\int_{\mathbb R}
h(r)[\operatorname{Re}\psi(1/2+ir)-\log\pi],dr.
\]

For any x > 1, Fourier inversion and a horizontal contour shift give

\[
\frac1{2\pi i}\int_{(c)}x^{-s}\Phi(s),ds=x^{-1/2}g(\log x),
\]

\[
\frac1{2\pi i}\int_{(c)}x^{-s}\Phi(1-s),ds=x^{-1/2}g(-\log x).
\]

For example, write s = c + it and a = c−1/2. Then Phi(s) = h(t−ia), and the shift of this Fourier integral contributes exp(a log x), which changes x^(−c) to x^(−1/2). The series in (2) is absolutely convergent on Re s = c, so termwise integration is valid. Finally Phi(0) = h(i/2) and Phi(1) = h(−i/2). This proves every term of (EF).

### Equivalent formula using rational primes

Define the Gaussian von Mangoldt coefficients by

\[
-\frac{\zeta_K'}{\zeta_K}(s)=\sum_{n\ge2}\Lambda_K(n)n^{-s}.
\]

They vanish away from rational prime powers, and the nonzero values are

| Rational prime | Coefficient |
| --- | --- |
| p = 2 | Lambda_K(2^k) = log 2 for every k ≥ 1 |
| p congruent to 1 modulo 4 | Lambda_K(p^k) = 2 log p for every k ≥ 1 |
| p congruent to 3 modulo 4 | Lambda_K(p^(2k)) = 2 log p; Lambda_K(p^(2k−1)) = 0 |

The last line of (EF) is therefore

\[
-\sum_{n\ge2}\frac{\Lambda_K(n)}{\sqrt n}
[g(\log n)+g(-\log n)].
\]

In particular, the inert prime contributes at length 2 log p, not log p. A split prime has two prime classes of norm p. These multiplicities should remain explicit in any numerical implementation or revised geometric comparison.

## 3. A concrete Hermitian form computed from arithmetic data

For phi in C_c^infinity(R), let

\[
\widetilde\phi(u)=\overline{\phi(-u)},\qquad
G_\phi(z)=\int_{\mathbb R}\phi(u)e^{izu}\,du,
\]

and define its autocorrelation

\[
C_\phi(u)=(\phi*\widetilde\phi)(u)
=\int_{\mathbb R}\phi(v)\overline{\phi(v-u)},dv.
\]

The entire Fourier transform of C_phi is

\[
h_\phi(z)=G_\phi(z)\overline{G_\phi(\overline z)}.
\tag{3}
\]

Only for real z is this equal to |G_phi(z)|². Replacing the right side of (3) by |G_phi(z)|² at a possibly nonreal zero would assume the desired conclusion and destroy holomorphicity.

Let M_− = integral phi(u) exp(−u/2) du and M_+ = integral phi(u) exp(u/2) du. The arithmetic side of (EF), applied to g = C_phi, defines the explicit real quadratic form

\[
\boxed{\begin{aligned}
Q_K(\phi)={}&2\operatorname{Re}(M_-\overline{M_+})\\
&+\frac1\pi\int_{\mathbb R}|G_\phi(r)|^2
[\operatorname{Re}\psi(1/2+ir)-\log\pi],dr\\
&-2\sum_{[\pi]}\sum_{m\ge1}
\frac{\log N(\pi)}{N(\pi)^{m/2}}
\operatorname{Re} C_\phi(m\log N(\pi)).
\end{aligned}}
\tag{Q}
\]

This form is defined without knowing any zeta zeros. Formula (EF) proves the exact identity

\[
Q_K(\phi)=\sum_\rho
G_\phi(\lambda_\rho)
\overline{G_\phi(\overline{\lambda_\rho})}.
\tag{4}
\]

The first line of (Q) is a cross product of two exponential moments; it is **not** a sum of their absolute squares. Neither the gamma contribution nor the prime contribution is termwise nonnegative. A proof of positivity has to control their sum.

If the support of phi has diameter at most L, its autocorrelation vanishes outside [−L,L]. Consequently only prime powers with m log N(pi) ≤ L occur in (Q). For every fixed test function, the arithmetic sum is finite. Increasing the support admits further prime powers; positivity in one bounded support window does not establish the universal assertion.

## 4. A proved equivalence, with a self-contained converse

**Theorem 2 (Gaussian Weil positivity criterion in additive coordinates).** The following assertions are equivalent:

1. Every zero of F is real, equivalently every nontrivial zero of zeta_K lies on Re s = 1/2.
2. Q_K(phi) ≥ 0 for every complex-valued phi in C_c^infinity(R).

The first condition is RH for zeta together with GRH for L(s,chi_(−4)), since zeta_K = zeta L(s,chi_(−4)) and neither factor has a pole inside the critical strip.

### Proof of necessity

If every lambda_rho is real, (4) becomes

\[
Q_K(\phi)=\sum_\rho |G_\phi(\lambda_\rho)|^2\ge0.
\]

The sum converges absolutely by the zero-count estimate and Fourier decay.

### Proof of sufficiency

Write W_K(g) for either side of (EF), viewed as a continuous linear functional on C_c^infinity(R). Continuity follows directly from the displayed arithmetic side on each fixed compact support, or from the zero sum and Fourier-decay seminorms.

Define the sesquilinear form, conjugate-linear in its first variable,

\[
\mathfrak Q_K(\phi,\psi)=W_K(\psi*\widetilde\phi).
\]

It is Hermitian: the zero multiset of F is invariant under conjugation, and (EF) gives

\[
\mathfrak Q_K(\phi,\psi)
=\sum_\lambda m_\lambda
G_\psi(\lambda)\overline{G_\phi(\overline\lambda)},
\tag{5}
\]

where lambda now runs over distinct zeros and m_lambda is the multiplicity. The assumed positivity of its diagonal gives Cauchy–Schwarz, including on the quotient by its null space.

For real t let (T_t phi)(u) = phi(u−t). Then G_(T_t phi)(z) = exp(izt)G_phi(z). In the product appearing in (5), simultaneous translation of both functions cancels exactly, even for nonreal lambda. Hence

\[
\mathfrak Q_K(T_t\phi,T_t\psi)=\mathfrak Q_K(\phi,\psi).
\]

For a fixed phi the correlation

\[
c_\phi(t)=\mathfrak Q_K(\phi,T_t\phi)
=\sum_\lambda a_\lambda e^{i\lambda t},\qquad
a_\lambda=m_\lambda G_\phi(\lambda)
\overline{G_\phi(\overline\lambda)},
\tag{6}
\]

satisfies |c_phi(t)| ≤ Q_K(phi) for every real t. The series in (6) converges absolutely and locally uniformly in t because sum |a_lambda| < infinity and |Im lambda| ≤ 1/2.

Its one-sided Laplace transform

\[
L_\phi(w)=\int_0^\infty e^{-wt}c_\phi(t),dt
\]

is therefore holomorphic throughout Re w > 0. Initially on Re w > 1/2, absolute convergence permits termwise integration and gives

\[
L_\phi(w)=\sum_\lambda\frac{a_\lambda}{w-i\lambda}.
\tag{7}
\]

The series on the right converges normally on compact sets avoiding its possible poles: the coefficients are absolutely summable, the lambda's are discrete, and the denominators grow at infinity. Thus it is a meromorphic function on the plane. Agreement with the holomorphic Laplace transform implies that it has no nonremovable pole in Re w > 0.

If F had a nonreal zero, conjugation symmetry would supply a zero lambda_0 with Im lambda_0 < 0. Then w_0 = i lambda_0 lies in Re w > 0. Choose phi so that G_phi(lambda_0) and G_phi(conj lambda_0) are both nonzero. Such a function exists explicitly: start with a smooth nonnegative bump of integral one and compress its support toward zero; its Fourier transform tends to one at each of these two fixed complex points. For that phi, a_(lambda_0) is nonzero, and (7) has a genuine simple pole at w_0 with residue a_(lambda_0). Distinct zeros have distinct pole locations, so other terms cannot cancel it. This contradicts holomorphicity of L_phi on the right half-plane.

Every lambda is therefore real. This proves the converse without assuming real ordinates, a zero-isolating interpolation theorem, or an unproved operator correspondence.

## 5. How positivity would provide the missing self-adjoint construction

The criterion offers a precise conditional construction from arithmetic data. If the inequality in Theorem 2 is proved, quotient C_c^infinity(R) by the null space of mathfrak Q_K and complete it. Translation descends to a unitary group, and it is strongly continuous because W_K is continuous on test functions and translation is continuous in their topology. Stone's theorem therefore produces a fixed self-adjoint generator.

There is a multiplicity point that should not be suppressed. The scalar translation construction has spectral measure

\[
\nu=\sum_\lambda m_\lambda\delta_\lambda,
\]

and its natural realization is multiplication by lambda in L²(nu). An atom of weight m does **not** create an m-dimensional eigenspace in L²(nu); it creates one eigenspace with a weighted norm. Thus this generator by itself is not yet an ordinary operator-trace realization with zero multiplicities.

After positivity is established, the positive spectral measure determined by the arithmetic functional has integer atomic masses by (EF). To match an ordinary trace, use the multiplicity realization

\[
\mathcal H_\nu=\bigoplus_{\lambda\in\operatorname{supp}\nu}
\mathbb C^{\nu(\{\lambda\})},\qquad
(H_\nu v)_\lambda=\lambda v_\lambda,
\]

\[
\operatorname{Dom}(H_\nu)=
\left\{v:\sum_\lambda\lambda^2\|v_\lambda\|^2<\infty\right\}.
\]

This is self-adjoint and has Hilbert–Schmidt nonreal resolvent because

\[
\sum_\lambda\frac{m_\lambda}{1+\lambda^2}<\infty.
\]

The Hadamard product then gives, with z_0 = −2i,

\[
\boxed{\frac{F'}F(z)-\frac{F'}F(z_0)
=\operatorname{Tr}\big((zI-H_\nu)^{-1}-(z_0I-H_\nu)^{-1}\big).}
\tag{8}
\]

The trace converges absolutely, and the constant term is precisely the entire correction required in the earlier conditional bridge. Explicitly, that bridge can use a(z) = (F'/F)(z_0)(z−z_0) plus any constant. No additional unproved trace identity is needed **once universal positivity is proved**.

This is a conditional reconstruction, not an unconditional solution of the operator problem. Defining the Hilbert norm from mathfrak Q_K before proving its positivity would assume exactly the missing theorem. Likewise, inserting real zero ordinates by hand would reverse the logical direction. The contribution of Theorem 2 is to identify a concrete, zero-independent arithmetic inequality whose proof would justify the Hilbert-space construction.

## 6. What the revised manuscript can correctly claim

The revised paper can state and prove (EF), the explicit arithmetic form (Q), and their equivalence to the Gaussian critical-line theorem. It can present the existing full-kernel construction as a separate positive operator family and ask for a **proved representation of Q_K as a positive form from that geometry**. Positivity of the existing Gram matrices is insufficient because no equality with Q_K has been established, and the prime-cycle tests already show that a naive identification is false.

An exact research target is therefore:

> Construct a Hilbert space V and a linear map J from C_c^infinity(R) into V, defined from the arithmetic-node geometry, and prove Q_K(phi) = ||J phi||² for every test function phi, with all pole, gamma, split-prime, inert-prime, and ramified-prime terms retained.

Such a representation would prove universal positivity and hence finish the Gaussian zero theorem by Theorem 2. It remains unproved. Finite matrix positivity, finitely many tested functions, or bounded support windows do not establish it.

## 7. Source context and attribution

Formula (EF) and Theorem 2 are a normalized version and self-contained proof of the classical Guinand–Weil explicit-formula/positivity framework, not a claim of a new RH criterion. The useful addition for this manuscript is its exact Gaussian normalization, its explicit prime splitting coefficients, and the proved connection to the requested resolvent identity.

Primary research sources checked for context on 2026-09-17:

- Alain Connes, [*Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*](https://arxiv.org/abs/math/9811068), 1998 preprint / Selecta Mathematica 1999. It develops the explicit-formula spectral viewpoint while distinguishing the unresolved zero-confinement issue.
- Alain Connes, Caterina Consani, Matilde Marcolli, [*The Weil proof and the geometry of the adeles class space*](https://arxiv.org/abs/math/0703392), 2007. It treats a trace pairing whose positivity supplies the zero theorem.
- Alain Connes, Caterina Consani, [*Weil positivity and Trace formula, the archimedean place*](https://arxiv.org/abs/2006.13771), 2020. Its local positivity work should not be confused with the global assertion in Theorem 2.

All constants, signs, and the sufficiency argument used in this note are derived above, rather than imported without checking from a different completion or Fourier convention.
