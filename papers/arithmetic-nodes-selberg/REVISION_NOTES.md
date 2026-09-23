# Corrected Arithmetic Nodes working revision

Date: September 17, 2026.

Main source: `tex/revised_article.tex`. Output: `pdf/arithmetic_nodes_revised.pdf`.

This is a new version based on the supplied June 2026 PDF, not an overwrite of the original or the different live source under `prime-equation/`. It is a research draft with proved results and an explicitly unresolved critical-line theorem.

## Retained and repaired

- Gaussian-rational nodes, the positive diagonal gap, and the full off-diagonal Bergman kernel, with conjugation conventions specified.
- A Bezout proof of uniqueness of reduced presentations and a proof that every denominator class occurs.
- The factorization-count predicate, Euler product, Gaussian Dedekind identification, and factorization as `zeta * L(chi_-4)`.
- Explicit full-kernel, prime-energy, and Gaussian torus operators, with domains and proved trace/determinant identities.
- The entire theta completion, including the Gaussian-unit factor `1/4`.
- The elementary two-eigenvalue primality theorem, stated for the ordinary coprimality graph on all residue vertices. It is not conflated with the full Gaussian numerator fiber.

## New analytic development

1. A strictly positive theta cosine kernel `Phi` representing `F(z)=Xi_K(1/2+iz)`, obtained by two integrations by parts with the boundary term proved from Poisson symmetry.
2. Positive moments and coefficients for `G(w)=F(i sqrt(w))`, with an entire-function growth bound of order at most `1/2`.
3. A self-contained Jensen-polynomial criterion and an exact Hermite/Newton-matrix criterion. Every matrix is built from theta moments without importing zero locations.
4. The normalized Gaussian Guinand–Weil explicit formula, with the correct pole terms, gamma integral, prime-power sign, and ramified/split/inert multiplicities.
5. A proof that positivity of its full arithmetic quadratic form is equivalent to real zeros, using translation correlations and their Laplace transforms.
6. Conditional reconstruction of a self-adjoint operator after positivity, with the multiplicity correction needed for an ordinary operator trace.
7. A proved degree-two Jensen inequality: `3 M1^2 - M0 M2 > 3/10^6`. Its proof combines theta bounds with a reproducible rational interval certificate, establishing two distinct negative roots for `J2` and positive definiteness of `H2`.
8. A uniform theorem: `log(Phi(sqrt(v)))` is strictly concave for every `v>0`. An exact integer interval certificate covers `[0,1]` in the square-root coordinate, with explicit infinite theta remainders; an analytic estimate covers the unbounded tail. A covariance argument then proves every shifted degree-two Jensen inequality, with no exceptional shift.
9. A fixed logarithmic-moment sequence defined from `G'/G`. Positivity of either nested Hankel family alone is equivalent to the desired zero theorem and implies positivity of the other. The strengthened proof uses bounded self-adjoint GNS multiplication, the ODE `G'=RG` on both half-planes, and positive coefficients to exclude nonnegative real zeros. The conditional trace realization restores zero multiplicities.
10. A precise determinant-one continuation theorem: continuous Hermitian matrices starting positive stay positive if their determinants remain one. The manuscript distinguishes unitary transfer adjoints, Gram self-adjointness, indefinite-form adjoints, and characteristic normalization. An independently established all-dimension arithmetic endpoint remains necessary.
11. Explicit factors for every shifted quadratic Hermite matrix: with `tau=-gamma_(n+1)/sqrt(gamma_(n+1)^2-gamma_n gamma_(n+2))`, the matrix `S=[[1,tau],[0,1]]` has determinant one and exactly factors the pivot-normalized matrix. Explicit positive self-adjoint and unitary polar factors have determinant one as well. Their block direct sums have proved domains and adjoint identities, but lack the compact resolvent needed for the zeta-zero bridge.
12. Exact theta-integral enclosures certify both 3×3 logarithmic Hankel blocks as positive definite. The resulting factors `S=R D^(-1/2)` are unit upper triangular, have determinant one, and agree on leading subblocks. Every square root is justified by a separately certified positive pivot; no presumed all-degree Cholesky decomposition is used.
13. A normalization compatible with dimension: positive pivot congruence preserves leading corners, unlike independent scalar determinant normalization. A nesting obstruction shows why imposing self-adjointness on the nested factors themselves, as well as determinant one at every size and nested squares, would force identity matrices. Adjoint pairs and self-adjoint Gram matrices are the correct compatible objects.
14. Strict positive-axis derivative inequalities: `(G^(n+1)(x))^2 > G^n(x) G^(n+2)(x)` for every derivative index and every `x>=0`. A discrete covariance proof establishes these from the uniform quadratic theorem. In particular the shifted logarithmic kernel is positive on this diagonal, and the coefficient-index distribution has variance less than its mean for `x>0`.
15. A genuine all-dimension result for a deformation: replacing `Phi(u)` by `exp(t u^2) Phi(u)` gives positive logarithmic Hankel matrices at every size for `t>=1/8`, by de Bruijn's original strip theorem with its scaling checked. The manuscript derives the coefficient evolution and an explicit sufficient backward Loewner inequality. That inequality remains unproved on `[0,1/8]`, so no result at `t=0` is inferred.
16. Two rigorous limitations of the proposed induction. An explicit positive analytic density with double-exponential decay, order-one-half transform, and strict square-root log-concavity has a negative shifted 2x2 Hankel determinant, certified by rational moment enclosures. Separately, a one-coefficient perturbation preserves any prescribed finite Hankel checks and every quadratic shift while introducing nonreal zeros. Neither is a counterexample to the actual Gaussian zeta conjecture.
17. A proved complex-diagonal criterion: nonnegativity of `-Im(G'(z) conjugate(G(z)))/Im(z)` throughout the upper half-plane implies full logarithmic-kernel positivity. Its proof uses vertical modulus monotonicity and the entire-function identity theorem, followed by the genus-zero product. The known critical strip reduces the sufficient region for the actual `G` to `y>0, x+y^2<=1/4`. This global inequality remains unproved; positive-axis diagonal information alone does not establish it.
18. Clarified the enriched state-space notation `Sigma'` following the user's definition. The manuscript retains the full kernel correlations there, with a separate denominator projection. A two-state example proves that positive self-adjoint Gram matrices normalized to determinant one can still have different characteristic divisors. This identifies the additional identity needed beyond a first-trace calculation.
19. Proved full enriched tensor reconstruction from `K_(s+t)=K_s K_t`: `Delta=M*` is an isometry, `M Delta=I`, and `Q=I-Delta M` projects onto `ker M`. The map `Psi -> (M Psi,Q Psi)` is unitary onto the reproduced space plus the full remainder. For compact weights `1+2=3`, an explicit exact calculation retains all `18=10+8` states and gives an 18-dimensional unitary coordinate matrix of determinant one. This construction is not reduced to the rank-ten multiplication image. The manuscript theorem is labeled `thm:enrichedreconstruction`.
20. Proved the conditional all-order trace bridge for an independently defined positive trace-class feature operator `T=J*J` on the complete enriched space. Matching `Tr(T^m)=c_(m-1)` for every `m>=1` gives `det(I+wT)=G(w)/G(0)` by logarithmic differentiation and analytic continuation. The self-adjoint operator `H=-T^(-1)` on `(ker T)^perp`, with its maximal diagonal domain, then has the exact trace-class resolvent identity. An equivalent sufficient identity matches integrated enriched Gram determinants to `a_m/a_0`; normalization volume factors remain in this identity. The theorem is labeled `thm:enrichedtracebridge`; its all-order arithmetic matching hypothesis is not discharged.
21. Derived the full retained block resolvent, including the remainder and its coupling. A Schur-complement trace includes the derivative of its effective operator, so the projected resolvent trace alone is insufficient. Complete finite packet cutoffs may preserve determinant one, while the completed-zeta characteristic determinant varies with the spectral parameter. The proposed infinite arithmetic carrier retains intact packets and still requires a dynamics, trace-class estimates, and the all-order arithmetic identity.

## Claims removed or restricted

- Automatic self-adjointness from compactness and an unproved identification of compact-dual and arithmetic operators.
- The forward-shift Euler determinant and the inverse-determinant zero inference.
- Equating positive kernel cycles with independent prime-power traces; the exact norm-2 packet disproves that identification.
- Using an arbitrary nonlinear Fredholm determinant as a fixed self-adjoint spectral determinant.
- Claimed equivalence to Fermat/Miller–Rabin or an unproved algorithmic speedup.
- A Goldbach existence claim inferred merely from an ambient node. The revised text retains only the exact reformulation.
- The assertion that the projected denominator arithmetic uniquely selects complex dimension two.

## Exact outstanding obligation

The critical-line theorem is still unproved. Any of the following would complete the relevant step:

- Prove `H_d` is positive semidefinite for **every degree d**, where `H_d` is the coefficient-built Hermite matrix in the revised manuscript.
- Prove either fixed logarithmic-derivative Hankel family positive semidefinite in **every dimension**. The explicit adjoint construction now reaches dimension three for both; a proof of every subsequent positive pivot would complete this route.
- Prove the arithmetic form `Q_K(phi)` is nonnegative for **every compactly supported smooth test function**, with all prime and archimedean terms included.
- Independently construct a fixed self-adjoint arithmetic operator satisfying the manuscript's completed-zeta resolvent identity.
- Establish the backward matrix bound in the heat-deformation section for every dimension of either Hankel family, or independently prove nonsingularity of those matrices throughout `[0,1/8]`.
- Establish the complex-diagonal inequality on `y>0, x+y^2<=1/4`, which would imply full positivity without independent off-diagonal checks.
- Specify one feature map and measure from the arithmetic nodes into the full enriched space, prove `T=J*J` trace class, and establish every identity `Tr(T^m)=c_(m-1)`, or equivalently the integrated Gram-volume identities for `a_m/a_0`. Finite fitted operators at separate orders do not establish the required single-operator identity.

The moment Gram matrices already proved positive are different from the Hermite matrices required for real zeros. No implication between those positivity statements is assumed. A finite range of degrees or support windows cannot supply the universal quantifier.

The new degree-two theorem is uniform in the shift, not the degree. It is not an all-degree proof. The companion Appell investigation also shows that the Jensen-Appell polynomials cannot be the successive orthogonal polynomials of an ordinary three-term Jacobi recurrence. The separate logarithmic-moment operator route is not excluded by that obstruction.

## Verification boundaries

`scripts/check_revised_moments.py` evaluates the positive-kernel identity and checks degrees 1–8 numerically at 70-digit precision. The results are in `results/revised-moment-checks.json`; finite theta/integration cutoffs and the lack of certified error bounds are recorded. The manuscript's analytic equivalence theorems do not depend on these diagnostics. No Lean verification is claimed.

Separately, `scripts/check_degree_two_certificate.py` uses exact integers, rational numbers, outward-rounded Taylor bounds, and integer square roots. It certifies the integral inequalities in Appendix A and the degree-two gap, with no floating-point arithmetic. Its analytic input includes Archimedes' classical rational bounds on pi. The output is `results/degree-two-certificate.json`. This establishes degree two only; numerical degree-three-through-eight results are not upgraded to proved inequalities.

Supporting derivations and independent review are in `notes/positivity-closure-revision.md`, `notes/explicit-formula-revision.md`, and `notes/revision-content-map.md`.

The uniform proof is in `notes/uniform-theta-route.md`, with the exact program `scripts/check_uniform_theta_concavity.py` and output `results/uniform-theta-concavity.json`. The program uses no floating-point operations: it derives pi from rational Machin bounds and exponentials from outward-rounded Taylor enclosures. It proves `L''''<-14` on `[0,1/10]` and `L'-u L''>7/2500` on `[1/10,1]`; evenness handles the vanishing at zero. The analytic tail proves `L'-u L''>(39/100)u` for `u>=1`. A separate agent independently audited the interval arithmetic, theta remainder, tail proof, and moment indexing. This is a computer-assisted proof, not a formal Lean proof.

The finite adjoint certificate is `scripts/check_adjoint_factor_certificate.py`, with full enclosures in `results/adjoint-factor-certificate.json`. It integrates coefficients `a0` through `a6` on `[0,4]` by midpoint Taylor formulas with rigorously bounded sixth-derivative remainder on each cell, includes the omitted theta series and integration tails, then encloses `c0` through `c5` and all six LDL pivots. It uses integers, fractions, and integer square roots only. The factors' six displayed off-diagonal intervals are checked by exact assertions. Independent code, analytic-bound, and factor-identity audits passed. This finite result does not supply the all-dimension quantifier.

The concavity counterexample uses `scripts/check_uniform_kernel_counterexample.py` and `results/uniform-kernel-counterexample.json`. All moment errors are bounded by rational Gaussian integrals; its strict negative determinant is a certified obstruction to a general inference, not an arithmetic-zero computation. The new heat and positive-axis theorems have independent analytic audits. Historical verification manifests preserve earlier artifact hashes; `results/uniform-continuation-manifest.json` records the preceding continuation stage.

The full compact reconstruction is reproduced by `scripts/check_compact_tensor_contraction.py`, with exact output in `results/compact-tensor-contraction.json`. It works over `Q(sqrt(2),sqrt(3))`, builds the ten reproduced and eight remainder basis vectors, and checks both inverse-adjoint identities and determinant one for the complete 18-dimensional matrix. It also verifies `M Delta=I`, `M E=0`, and `Q=E E*`, including self-adjointness, idempotence, and trace eight of the remainder projection. This is an exact finite algebraic verification, not an infinite-dimensional arithmetic trace identity or a Lean proof. The analytic bridge and its precise unproved matching condition are documented in `notes/trace-moment-bridge.md`; the retained decomposition and full block resolvent are in `notes/enriched-tensor-bridge.md`.
