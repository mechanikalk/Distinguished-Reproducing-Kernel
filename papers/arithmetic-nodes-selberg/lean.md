# Formalization map and boundaries

No Lean proof was added or executed for this review. None of the analytic hypotheses below should be presented as already discharged by repository axioms or by naming a structure a "closure datum."

Potential bounded formalization tasks:

1. Finite norm-increasing transition matrices are nilpotent, hence det(I-T)=1.
2. Reciprocal meromorphic functions have opposite zero/pole orders.
3. A unilateral monoid shift satisfies S* S=I and S S*=the projection onto divisible denominator classes.
4. The two-point compact-continuation Gram determinant is negative for t>0.
5. The Gaussian ideal/class bijection and the convergent Dirichlet-series identity.
6. The connected regular graph two-eigenvalue characterization.

Analytic tasks needing separate library support and proofs:

- Gaussian Poisson summation, Mellin integration, and locally uniform convergence of the theta integral.
- The Hilbert–Schmidt regularized determinant and its logarithmic derivative.
- The conditional resolvent bridge, with an actual self-adjoint domain and compact resolvent.
- Hurwitz preservation for finite determinant limits.

The research gap is **existence of the appropriate arithmetic operator and its zeta-zero trace identity**. Formalizing the implication from that assumption would not formalize RH or GRH. The Python checks in `results/` are exact finite calculations or numerical diagnostics, not machine-checked proofs of the infinite analytic statements.

The follow-up `tex/operator_construction.tex` adds analytically proved full-kernel, prime-mode, and torus identities, but no Lean verification. Bounded additions suitable for formalization include the eight-node Gram packet's exact second trace `1574453/11664000`, the semigroup coefficient mismatch, and the rational lower bound `19/96` after the stated theta estimate. The inverse-kernel domain and determinant argument require compact-operator spectral theory; the entire rank-one pencil requires analytic integration and Fredholm determinant support.

The revised article adds an exact degree-two certificate using Python integers and fractions. It has been independently inspected and rerun, but is not a Lean theorem. A useful bounded formalization task is to connect its rational exponential/square-root enclosures and endpoint sums to the stated theta integral bounds, then derive `3 M1^2-M0 M2>3/10^6`. Formalizing this finite result would not discharge all Jensen degrees or prove RH/GRH.

The uniform follow-up adds a computer-assisted proof of strict square-root log-concavity for the full Gaussian theta kernel and all shifted degree-two Jensen inequalities. Formalization would need: soundness of directed integer interval arithmetic; Machin and alternating Taylor bounds; the omitted theta-derivative tail estimate; the analytic `u>=1` estimate; evenness at zero; and the covariance-to-moment argument. The Python certificate is reproducible and independently audited, but not proof-assistant checked.

The fixed logarithmic-moment/GNS criterion and determinant-one Hermitian continuation theorem are additional formalization targets. The criterion has been sharpened: either Hankel family alone suffices, using the entire function's positive coefficients. Positivity at every dimension is still a hypothesis. A structure naming determinant one and adjoint compatibility is insufficient unless its independently proved arithmetic endpoint gives the required matrices.

The adjoint construction adds exact factor and polar identities in dimension two for every shift, proved closed direct-sum domains, and certified logarithmic Hankel factors through dimension three. Useful bounded formalization targets are the LDL/pivot-congruence identities, the sixth-derivative midpoint integration remainder and tail enclosures, and the six exact pivot comparisons. They are not currently Lean-verified. The compatible self-adjoint-factor nesting obstruction is also finite-dimensional and algebraic.

The continuation investigation adds a discrete covariance proof of all positive-axis derivative Laguerre inequalities, a classical strip-theorem application giving all-size positivity for heat parameter `t>=1/8`, and a conditional integrating-factor estimate for backward matrix positivity. Formalizing these implications would still leave the backward bound at `t=0` unproved. The explicit comparison-density counterexample has a short exact rational certificate suitable for bounded formalization, including the Gaussian moment-error bounds that connect the arithmetic to the analytic density. No proof assistant was run for this stage.

The enriched construction supplies a bounded algebraic formalization target: the complete compact weights `1+2=3` tensor decomposition has dimension `18=10+8`, and its explicitly specified matrix is unitary with determinant one. `scripts/check_compact_tensor_contraction.py` verifies the identities exactly over `Q(sqrt(2),sqrt(3))`, including `Delta=M*`, `M Delta=I`, the orthonormal remainder basis, and `Q=I-Delta M=E E*`. A formal proof can use the printed basis ordering and exact coefficients in `results/compact-tensor-contraction.json`. It must retain all eight remainder coordinates; replacing the enriched target by only the ten-dimensional product space would formalize a different map.

Further analytic formalization targets are the RKHS product-kernel coisometry theorem, the unitary enriched reconstruction, Hilbert--Schmidt feature analysis and positive trace-class `T=J*J`, the cyclic trace and exterior-power Gram-integral formulas, and the implication from all trace moments to the completed-zeta determinant. The manuscript labels are `thm:enrichedreconstruction` and `thm:enrichedtracebridge` in `tex/revised_enriched_bridge.tex`. The all-order arithmetic moment identities remain hypotheses. Proving the conditional bridge, or verifying the finite determinant-one matrix, would not prove those hypotheses or the zero theorem. No Lean verification was performed for this stage.
