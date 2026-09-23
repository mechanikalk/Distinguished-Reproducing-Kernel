# Explicit arithmetic operators and their exact identities

Date: 2026-09-17. This note develops the arithmetic operator constructions independently of the disputed Section 12 of the supplied manuscript. Every identity below is proved from the Gaussian denominator monoid or its theta series. None identifies the zeros of the completed zeta function with the spectrum of a fixed self-adjoint operator.

## 1. A concrete geometric norm operator

Let M be the monoid of nonzero Gaussian integers modulo the four units, including the unit class. Put H = l²(M), with orthonormal basis e_[q], and define

    A e_[q] = N(q)e_[q],
    D(A) = {x : Σ_[q] N(q)² |x_[q]|² < ∞}.

This is a positive self-adjoint multiplication operator. Its lower bound is 1. For every R there are only finitely many classes with N(q) ≤ R, so A has compact resolvent. For p > 1,

    Tr A^(-p) = (1/4) Σ_(a,b)≠(0,0) (a²+b²)^(-p) < ∞.

Convergence follows, for example, by grouping lattice points into dyadic annuli: the annulus 2^k ≤ |(a,b)| < 2^(k+1) contains O(4^k) points and contributes O(2^((2−2p)k)). In particular A^(-1) is Hilbert–Schmidt. It is not trace class: each square annulus 2^k ≤ max(|a|,|b|) < 2^(k+1) contains a constant multiple of 4^k points of squared norm at most 2·4^(k+1), and therefore contributes a fixed positive amount to Σ 1/(a²+b²).

There is a compact geometric realization, fully specified rather than assumed from compact duality. On the flat torus T² = R²/Z², use the Fourier basis

    f_v(x) = exp(2πi v·x),  v ∈ Z².

Let C₄ act by quarter turns, and restrict L²(T²) to its C₄-invariant, mean-zero subspace V. The orbit vectors

    b_[v] = (1/2) Σ_(u∈C₄) f_(uv),  v ≠ 0,

form an orthonormal basis of V: every nonzero orbit contains exactly four vectors and different orbits are disjoint. The unitary map e_[q] ↦ b_[v(q)] identifies A with

    (−Δ_T²)/(4π²) restricted to V,

with its Fourier-defined self-adjoint domain, equivalently H²(T²) ∩ V. This is the Gaussian unit quotient of a flat torus; it is not an identification with CH² or CP².

For t > 0 the heat semigroup is trace class and

    Tr exp(−πtA) = Σ_[q] exp(−πtN(q)) = (Θ(t)−1)/4,
    Θ(t) = Σ_(a,b)∈Z² exp(−πt(a²+b²)).

For Re s > 1 the functional-calculus operator A^(−s) is trace class, with trace norm Σ_[q] N(q)^(−Re s), and

    Tr A^(−s) = ζ_Q(i)(s).

This is an exact spectral-zeta identity. It associates the Gaussian zeta with the norms of Fourier frequencies, not its own complex zeros.

## 2. The logarithmic Hamiltonian and bosonic prime modes

Define

    H_log = log A,
    H_log e_[q] = log N(q)e_[q],
    D(H_log) = {x : Σ_[q] (log N(q))² |x_[q]|² < ∞}.

It is nonnegative self-adjoint and has vacuum eigenvalue 0 at the unit class. For Re s > 1,

    exp(−s H_log) = A^(−s),
    Tr exp(−s H_log) = ζ_Q(i)(s).

The complex-time exponential is defined by the diagonal functional calculus. Its trace is absolutely convergent in that half-plane. This is a partition function identity, not a characteristic determinant identity.

To exhibit the Euler product at the operator level, let P be the Gaussian prime classes and let h act on l²(P) by

    h e_π = log N(π)e_π,
    D(h) = {y : Σ_π (log N(π))² |y_π|² < ∞}.

The bosonic Fock space Γ_s(l²(P)) has a normalized occupation basis |n⟩, where n : P → {0,1,2,...} has finite support. Its diagonal second quantization satisfies

    dΓ(h)|n⟩ = (Σ_π n_π log N(π)) |n⟩,

with the maximal square-summability domain for these eigenvalues. Unique factorization gives a unitary map

    |n⟩ ↦ e_[∏_π π^(n_π)]

which carries dΓ(h) to H_log, including their domains. Thus the Fock construction is exact and does not assume anything about zeta zeros.

For Re s > 1, D(s) = exp(−s h) is trace class. Indeed,

    Σ_π |N(π)^(−s)| ≤ Σ_[q] N(q)^(−Re s) < ∞.

It depends holomorphically on s in trace norm; on a compact subset of this half-plane, factors (log N(π))^k are dominated by N(π)^ε with sufficiently small ε. Also ||D(s)|| ≤ 2^(−Re s) < 1. Its ordinary Fredholm determinant gives

    det(I−D(s)) = ∏_π (1−N(π)^(−s)),
    Tr exp(−s H_log) = det(I−D(s))^(−1).

The second identity can be proved first for finitely many prime modes by geometric series and then by absolute convergence. Differentiation is justified in the same half-plane and yields

    −ζ'_Q(i)(s)/ζ_Q(i)(s)
       = Tr [h D(s)(I−D(s))^(−1)]
       = Σ_π Σ_(m≥1) log N(π) N(π)^(−ms).

The product hD(s) is trace class by the preceding logarithmic domination, and (I−D(s))^(−1) is bounded. This is a genuine trace formula for the Euler logarithmic derivative. Its spectral parameter occurs exponentially in a prime-mode Hamiltonian. It is not the resolvent trace required in the review's conditional theorem.

The original forward prime shifts have a precise place in this Fock model: they increase one occupation number by one with coefficient 1. They are unilateral isometries, not the bounded diagonal D(s). Replacing the shifts by D(s) is a change of operator, not a proof that the shift determinant was correct.

## 3. Why the explicit self-adjoint operators do not finish the critical-line argument

Although H_log has compact resolvent, its resolvent is not in any finite Schatten class. The distinct denominator classes [n] for positive rational integers n already contribute energies 2 log n, so, for z off the real spectrum and every p > 0,

    Σ_[q] |log N(q)−z|^(−p)
       ≥ Σ_(n≥2) |2 log n−z|^(−p) = ∞.

The divergence follows because any power of log n grows more slowly than, for example, n^(1/2), so the summands eventually dominate a constant multiple of n^(−1/2). In particular H_log does not satisfy the Hilbert–Schmidt resolvent assumption in the conditional bridge. Analytic continuation of its scalar heat trace does not extend exp(−sH_log) as a trace-class operator into Re s ≤ 1.

The norm operator A does have Hilbert–Schmidt resolvent, but its regularized determinant has the wrong divisor. Its canonical determinant is

    det₂(I−zA^(−1)) = ∏_[q] (1−z/N(q)) exp(z/N(q)).

The product converges normally because Σ N(q)^(−2) < ∞. Its zeros are positive integer norms, with their ideal-counting multiplicities. For |z| < 1,

    log det₂(I−zA^(−1)) = −Σ_(k≥2) ζ_Q(i)(k) z^k/k.

Its logarithmic derivative is

    Tr[(zI−A)^(−1)+A^(−1)]
      = Σ_[q] [1/(z−N(q))+1/N(q)],

where the combined operator is trace class even though its two summands separately need not be trace class.

An elementary positive-value check proves an actual mismatch, rather than merely a lack of a proposed proof. Let F(z) = Xi_Q(i)(1/2+iz), and write

    I₀ = ∫₁^∞ (Θ(t)−1)t^(−1/2) dt.

For t ≥ 1, put x = exp(−πt) < 1/16. Since n² ≥ n for n ≥ 1,

    Θ(t)−1 ≤ 4x/(1−x)² < 5x.

It follows that I₀ < 5 exp(−π)/π < 5/48. The exact theta representation gives, for real z,

    F(z) = 1/4 − (z²+1/4)/2
                  ·∫₁^∞ (Θ(t)−1)t^(−1/2)cos(z log t) dt.

Consequently

    F(0) > 91/384 > 0,
    F(1) ≥ 1/4 − (5/8)I₀ > 71/384 > 0.

H_log has eigenvalue 0, and A has eigenvalue 1, while F vanishes at neither point. Therefore the unmodified operators H_log and A cannot have the required spectral determinant divisor, even if an everywhere nonvanishing entire scalar factor is allowed. This rules out those specific identifications, not every possible arithmetic operator construction.

## 4. Exact completed theta identity as an operator formula

The heat-trace construction does give the entire completed function by a rigorously convergent operator integral. Define

    J(s) = ∫₁^∞ exp(−πtA)(t^(s−1)+t^(−s)) dt.

This is a Bochner integral in trace class for every complex s, because its trace norm is bounded on compact s sets by an exponentially decaying function of t times a fixed power of t. All s derivatives satisfy the same bound with powers of log t. Thus J(s) is an entire trace-class-valued function. The exact continuation is

    Xi_Q(i)(s) = 1/4 + s(s−1) Tr J(s).

The proof uses the previously derived Poisson identity Θ(t) = t^(−1)Θ(1/t), not spectral assumptions about zeros. Equivalently, for each norm λ ≥ 1 define the entire function

    j_s(λ) = ∫₁^∞ e^(−πtλ)(t^(s−1)+t^(−s)) dt;

then J(s) = j_s(A). The equality is genuine functional calculus, but a trace can vanish by cancellation without any eigenvalue of A becoming nonreal or approaching a spectral parameter.

## 5. Audit of an entire rank-one Fredholm pencil

For completeness, the theta identity can be converted to an entire Fredholm determinant without presuming any zero theorem. It should be presented only as a packaging lemma, not as the missing Selberg bridge.

Let μ be the finite positive measure on [1,∞) defined by

    dμ(t) = (Θ(t)−1)dt,

and let K = L²([1,∞), μ). Define 1(t) = 1 and

    u_s(t) = t^(s−1)+t^(−s),
    B(s)x = −s(s−1)u_s · ∫₁^∞ x(t)dμ(t).

The integral is a bounded complex-linear functional on K. Every u_s belongs to K, since μ decays exponentially and u_s grows only polynomially in t for fixed s. More precisely, on any compact s set, u_s and each s derivative are bounded by C(t^C+t^C)(1+|log t|^k), with an integrable square against μ. Dominated convergence of these derivatives makes s ↦ u_s an entire K-valued map. Therefore B(s) is an entire trace-class-valued family of rank at most one, with

    ||B(s)||₁ = |s(s−1)| · ||u_s||_(L²μ) · ||1||_(L²μ),
    Tr B(s) = −s(s−1) ∫₁^∞ u_s dμ.

The rank-one Fredholm formula now proves

    det(I−B(s)) = 1−Tr B(s)
       = 1+s(s−1)∫₁^∞ (Θ(t)−1)(t^(s−1)+t^(−s))dt
       = 4 Xi_Q(i)(s).

This identity is entire and non-circular: all coefficients were specified using the Gaussian lattice, not zeta zeros. But its non-circularity does not make it the missing spectral theorem. It is a nonlinear, s-dependent pencil, not I−(z−z₀)(H−z₀I)^(−1) for one self-adjoint H.

On the critical line s = 1/2+iz with z real, u_s(t) = 2t^(−1/2)cos(z log t), and −s(s−1) = z²+1/4 is real. Nevertheless B(s) is not self-adjoint: the rank-one operator u_s ⊗ 1 has adjoint 1 ⊗ u_s, and these agree only when u_s is a real scalar multiple of 1. That never occurs here, since u_s is nonconstant on the support of μ. Its coefficients being real on that line is insufficient.

Even a nonlinear pencil self-adjoint at every real z would not imply real zeros of its determinant: the one-dimensional pencil L(z) = 1+z² is self-adjoint for real z and has zeros at z = ±i. A fixed self-adjoint operator with a linear spectral parameter, or a separately established equivalent condition, is the essential missing requirement.

## 6. What is established and what remains

Established constructions:

1. A geometric positive self-adjoint norm operator on a fully specified compact torus quotient, with exact heat trace and Gaussian spectral zeta.
2. Its logarithmic Hamiltonian and exact bosonic prime-mode representation, with a trace-class Euler Fredholm determinant and logarithmic-derivative trace for Re s > 1.
3. An entire trace-class functional calculus formula for Xi_Q(i).
4. An entire rank-one Fredholm determinant identity for Xi_Q(i), explicitly identified as a nonlinear scalar packaging.
5. Concrete proofs that the two natural fixed self-adjoint operators do not have the required determinant divisor.

The review's sufficient resolvent theorem still needs an independently constructed fixed self-adjoint operator whose real spectral parameter is the zero ordinate and whose regularized resolvent trace equals F'/F up to an entire correction. The constructions here neither establish that identity nor construct it from the full off-diagonal arithmetic-node Bergman kernel.
