# Gaussian torus operator: exact trace identities and a precise obstruction

Date: 2026-09-17. This note proves a self-adjoint arithmetic operator construction and its trace identities. It does **not** construct the zero-ordinate operator required by the conditional theorem in `tex/main.tex`. In fact, the operator constructed here cannot satisfy that theorem's resolvent identity, and the failure can be proved at the single point z = 1.

## 1. Hilbert space, operator, and explicit denominator correspondence

Let T = R²/Z² = C/Z[i], with Lebesgue probability measure. For a Gaussian integer q = a + ib, put

\[
e_q(x,y)=\exp(2\pi i(ax+by)),\qquad N(q)=a^2+b^2.
\]

The e_q form an orthonormal Fourier basis of L²(T). Let C₄ act by quarter turns, and define the closed Hilbert subspace

\[
\mathcal H=\{f\in L^2(T): f(iz)=f(z),\ \int_T f=0\}.
\]

Every nonzero Gaussian integer has exactly four distinct unit associates. For each associate class [q], define

\[
\phi_{[q]}=\frac12\sum_{u\in\{1,i,-1,-i\}}e_{uq}.
\]

These are orthonormal because their Fourier supports are disjoint four-element sets, and the factor 1/2 normalizes their norms. They span H because C₄ invariance is precisely equality of the Fourier coefficients on each unit orbit. Consequently

\[
U:\ell^2((\mathbb Z[i]\setminus\{0\})/\mathbb Z[i]^\times)\longrightarrow\mathcal H,
\qquad U\delta_{[q]}=\phi_{[q]},
\]

is a specified unitary map, not merely a formal correspondence.

Define

\[
A=-\frac1{4\pi^2}\Delta_T\big|_{\mathcal H},\qquad
D(A)=H^2(T)\cap\mathcal H.
\]

Equivalently,

\[
A\phi_{[q]}=N(q)\phi_{[q]},\qquad
D(A)=\left\{\sum c_{[q]}\phi_{[q]}:
\sum N(q)^2|c_{[q]}|^2<\infty\right\}.
\]

This is a positive self-adjoint operator: under U it is the maximal multiplication operator by the positive real sequence N(q). For completeness, if v lies in the adjoint domain, testing against individual basis vectors forces the coefficients of A* v to be N(q)v_[q]. Thus the adjoint domain is exactly the displayed square-summability domain, and A* = A. Finite Fourier sums are a core by truncation in the graph norm.

Every bounded norm interval contains finitely many Gaussian integers, so A has compact resolvent. Its eigenvalue n has multiplicity

\[
m_A(n)=r_2(n)/4,
\]

where r₂(n) counts signed, ordered representations n = a² + b². In particular, 1 is an eigenvalue of multiplicity one. The orbit-space interpretation is optional: defining the operator on the invariant torus subspace has already fixed its domain and avoids unstated choices at quotient singularities.

This construction uses the paper's **denominator projection**. It does not retain numerator coordinates, numerator gaps, or the off-diagonal complex-hyperbolic Bergman kernel. It therefore supplies a concrete arithmetic operator, but does not identify the paper's full node-kernel operator with a torus Laplacian.

## 2. Exact spectral-zeta and heat-trace identities

For Re s > 1, A^(-s) is trace class and

\[
\boxed{\operatorname{Tr}(A^{-s})
=\sum_{[q]}N(q)^{-s}
=\frac14\sum_{(a,b)\ne(0,0)}(a^2+b^2)^{-s}
=\zeta_{\mathbb Q(i)}(s).}
\]

Absolute convergence follows, for example, by grouping the lattice into dyadic annuli: an annulus of radius comparable to 2^k contains O(2^(2k)) lattice points and each summand has magnitude O(2^(-2k Re s)). The last identification uses that every nonzero ideal of Z[i] is principal and has exactly one generator class modulo the four units. Unique factorization then gives the prime-ideal Euler product on the same half-plane.

For every t > 0, the heat semigroup is positive and trace class, with

\[
\boxed{\operatorname{Tr}(e^{-\pi tA})
=\frac14(\Theta(t)-1),\qquad
\Theta(t)=\sum_{(a,b)\in\mathbb Z^2}e^{-\pi t(a^2+b^2)}.}
\]

This is a direct evaluation in an orthonormal eigenbasis. Gaussian Poisson summation gives Θ(t) = t^(-1)Θ(1/t). Hence the trace has both a spectral expansion and the exact dual-lattice evaluation

\[
\operatorname{Tr}(e^{-\pi tA})
=\frac1{4t}-\frac14+\frac1{4t}(\Theta(1/t)-1).
\]

In particular, its singular behavior is 1/(4t) − 1/4, with an exponentially small remainder as t tends to zero. Termwise Mellin integration, justified by absolute convergence for Re s > 1, yields

\[
\pi^{-s}\Gamma(s)\operatorname{Tr}(A^{-s})
=\int_0^\infty\operatorname{Tr}(e^{-\pi tA})t^{s-1}\,dt.
\]

Splitting at t = 1 and applying the dual-lattice identity proves the exact completion already present in the review:

\[
\Xi_K(s)=\frac14+\frac{s(s-1)}4
\int_1^\infty(\Theta(t)-1)(t^{s-1}+t^{-s})\,dt.
\]

Here Xi_K(s) = s(s−1)π^(−s)Γ(s)ζ_K(s); the integral gives an entire continuation and proves its functional equation. Thus all normalization constants come from the explicit operator, not from an unproved analogy.

## 3. An exact logarithmic-derivative identity, with its correct interpretation

Let B = log A by the self-adjoint functional calculus. Its domain is

\[
D(B)=\left\{\sum c_{[q]}\phi_{[q]}:
\sum(\log N(q))^2|c_{[q]}|^2<\infty\right\}.
\]

For Re s > 1,

\[
\operatorname{Tr}(e^{-sB})=\zeta_K(s),\qquad
\operatorname{Tr}(B e^{-sB})=-\zeta_K'(s).
\]

The differentiated sum is absolutely convergent by the annulus estimate with one additional logarithm. The Euler product is nonzero there, so division gives

\[
\boxed{\frac{\operatorname{Tr}(B e^{-sB})}
{\operatorname{Tr}(e^{-sB})}
=-\frac{\zeta_K'}{\zeta_K}(s)
=\sum_{[\pi]}\sum_{m\ge1}\log N(\pi)N(\pi)^{-ms}.}
\]

For real s > 1 this is the mean energy of the Gibbs density e^(−sB)/Tr(e^(−sB)). For complex s it is the same algebraic trace quotient without a positivity interpretation. This is a fully proved prime-power identity, but it is a **quotient of heat traces**, not the regularized resolvent trace of a zero-ordinate operator. Analytic continuation of the scalar quotient does not make the two original operators trace class in the critical strip.

Indeed B has exponentially increasing eigenvalue counting function: the elementary lattice estimate gives #\{[q]: N(q) ≤ X\} = πX/4 + O(√X). Therefore #\{eigenvalues of B ≤ E\} = πe^E/4 + O(e^(E/2)). Although B has compact resolvent, its resolvent is not Hilbert–Schmidt (in fact it is in no finite Schatten class). There are order e^E eigenvalues in successive fixed-width energy windows, while any inverse power of their distance to a fixed nonreal point decays only polynomially in E.

## 4. The torus operator's actual regularized resolvent identity

For any nonreal z₀, the resolvent (A − z₀I)^(-1) is Hilbert–Schmidt, because

\[
\sum_{[q]}|N(q)-z_0|^{-2}<\infty.
\]

This follows from the convergence argument for ζ_K(2), after discarding finitely many terms. In contrast, the resolvent is not trace class: the two-dimensional lattice count makes the sum of 1/N(q) diverge.

For z and z₀ off the spectrum, the following trace is absolutely convergent:

\[
R_A(z,z_0)=\operatorname{Tr}\big((zI-A)^{-1}-(z_0I-A)^{-1}\big)
=\sum_{[q]}\left(\frac1{z-N(q)}-\frac1{z_0-N(q)}\right).
\]

The two summands combined are O(N(q)^(-2)), uniformly when z and z₀ range over compact subsets of the resolvent set. Equivalently, the resolvent identity expresses the difference as a scalar times a product of two Hilbert–Schmidt operators.

For Re z < 1 and Re z₀ < 1 one obtains the explicit heat-integral formula

\[
\boxed{R_A(z,z_0)
=-\frac14\int_0^\infty
(e^{uz}-e^{uz_0})(\Theta(u/\pi)-1)\,du.}
\]

To prove it, integrate each exponential term using 1/(z−N) = −∫₀∞ e^(−u(N−z))du. At u = 0, the exponential difference is O(u), while Θ(u/π) − 1 = π/u − 1 plus an exponentially small term divided by u; their product is bounded. At infinity, Θ(u/π) − 1 = O(e^(−u)), so both terms are integrable under the stated real-part restrictions. These estimates justify interchange of integral and sum. Meromorphic continuation in z gives the same resolvent formula throughout its natural domain.

For z₀ = −2i, define

\[
D_A(z)=\det{}_2\!\left(I-(z-z_0)(A-z_0I)^{-1}\right)
=\prod_{[q]}\left(1-\frac{z-z_0}{N(q)-z_0}\right)
\exp\left(\frac{z-z_0}{N(q)-z_0}\right).
\]

The square-summability estimate proves local uniform convergence of this canonical product and

\[
\frac{D_A'}{D_A}(z)=R_A(z,z_0).
\]

Its zeros are precisely the positive Gaussian norms, with the multiplicities r₂(n)/4. This is an exact regularized determinant theorem for the operator actually constructed.

## 5. A strict obstruction to the requested zero-spectrum identity

Put F(z) = Xi_K(1/2 + iz), as in the review. The requested identity would be

\[
\frac{F'}F(z)=a'(z)+R_A(z,z_0)
\]

on a nonempty open convergence region, for some entire a. Such an identity would analytically continue, or equivalently integrate to F = C e^a D_A as entire functions. It is impossible for this A.

One structural proof is immediate. F is even. Since D_A(1) = 0, equality would force F(1) = F(−1) = 0. But D_A(−1) is nonzero since A is positive, and the zero-free factor C e^a cannot repair this mismatch.

A quantitative proof also excludes the obvious doubling A ⊕ (−A), and the doubling of √A. The theta completion gives

\[
F(1)=\frac14-\frac58 J,\qquad
J=\int_0^\infty(\Theta(e^u)-1)e^{u/2}\cos u\,du.
\]

For t ≥ 1 set r = e^(−πt). Since n² ≥ n for n ≥ 1,

\[
\sum_{n\ge1}e^{-\pi t n^2}\le\frac r{1-r},\qquad
\Theta(t)-1\le\frac{4r}{(1-r)^2}<5e^{-\pi t}.
\]

The strict last inequality uses r ≤ e^(−π) < 1/20 and 4/(1−1/20)² < 5. Therefore

\[
|J|\le\int_1^\infty(\Theta(t)-1)t^{-1/2}\,dt
<\frac{5e^{-\pi}}\pi<\frac1{12},
\]

where π > 3 and e³ > 20 suffice for the final elementary bound. Consequently

\[
\boxed{F(1)>\frac14-\frac5{96}=\frac{19}{96}>0.}
\]

The meromorphic function F'/F is regular at 1, whereas R_A has a simple pole there with residue +1. An entire a' cannot cancel that pole. The same pole remains for A ⊕ (−A) and √A ⊕ (−√A), since each still has eigenvalue 1. Thus these natural modifications do not supply the conditional bridge either.

This conclusion does not say that every arithmetic operator fails. It says exactly that the operator above and the stated elementary doublings fail, despite their exact spectral-zeta and heat-trace formulas.

## 6. Why a spectral zeta is not a spectral determinant

The statement Tr(A^(−s)) = ζ_K(s) says the positive **norms** are eigenvalues and the zeta is formed by summing their negative powers. It does not say the complex **zeros** of that sum are eigenvalues of A. These are different constructions in different spectral parameters. For example, the positive self-adjoint finite matrix diag(1, 2, 2) has spectral zeta

\[
1+2\cdot2^{-s}=1+2^{1-s},
\]

whose zeros have Re s = 1, while the matrix spectrum is {1, 2}. Self-adjointness alone places no proposed critical-line restriction on zeros of a trace of complex powers.

The essential remaining step for the original task is an independent operator H whose regularized determinant has the divisor of **F**, rather than the divisor of the norm spectrum. One must prove the specified trace identity with a globally entire correction; it cannot be inferred from the correct identity for Tr(A^(−s)).

## 7. Primary-source context checked for this investigation

The proofs above are self-contained and require no unverified transfer from another paper. For perspective on the distinction between an explicit formula and positive Hilbert-space spectral realization, the following primary research sources were checked on 2026-09-17:

- Alain Connes, [*Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*](https://arxiv.org/abs/math/9811068), 1998 preprint / Selecta Mathematica 1999. Its abstract distinguishes a realization of critical zeros from possible off-line resonances and describes a reduction to a trace-formula statement, rather than claiming the full zero theorem.
- Alain Connes, Caterina Consani, Matilde Marcolli, [*The Weil proof and the geometry of the adeles class space*](https://arxiv.org/abs/math/0703392), 2007. The explicit-formula realization is accompanied by a separate positivity condition equivalent to the zero theorem.
- Alain Connes, Caterina Consani, [*Weil positivity and Trace formula, the archimedean place*](https://arxiv.org/abs/2006.13771), 2020. Its treatment of the archimedean component does not itself establish global Weil positivity.

These comparisons support the methodological caution only. They are not invoked as a substitute for a proof of the missing arithmetic-node operator identity.
