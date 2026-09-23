# Constructed operators and proved identities

Source: `tex/operator_construction.tex`, September 17, 2026. These are mathematical proofs with supporting diagnostics; no Lean verification is claimed.

| Construction | Proved identity or property | Limit for the critical-line proof |
|---|---|---|
| Full Bergman kernel: `C(s) = sum_[q] N(q)^(-s) B_[q]`, where `B_[q]` averages all normalized node projections in the reduced denominator fiber | Trace-norm holomorphic for `Re(s)>1`; `Tr C(s)=zeta_Q(i)(s)`; positive, self-adjoint, injective for real `s>1` | This trace uses the normalized diagonal. Higher traces retain the kernel geometry and do not automatically become prime-power sums. |
| Fredholm determinant `det(I-u C(s))` | Convergent cyclic-kernel expansion; negative derivative at `u=0` equals zeta | Zeta is the first coefficient, not the full determinant. |
| Heat-semigroup test | `Tr C(sigma)^2 = 1 + (1/4) 2^(-sigma) + O(4^(-sigma))`, whereas `Tr C(2 sigma)=1+O(4^(-sigma))` | No fixed operator has `C(sigma)=exp(-sigma H)` throughout `sigma>1`. |
| Prime-fiber kernel operator `C_pr(s)` | Its norm-2 packet has `Tr B_2^2=1574453/11664000` | An Euler determinant requires this coefficient to be 1. The proposed identity fails. |
| Fixed inverse-kernel operator `H_B=C(2)^(-1) direct-sum (-C(2)^(-1))` | Self-adjoint on `Ran C(2) direct-sum Ran C(2)`; trace-class resolvent; `D_B=det(I-z^2 C(2)^2)` and `D_B'/D_B=Tr(z-H_B)^(-1)` | It has an eigenvalue in `(0,1)`, while `F(z)=Xi_K(1/2+iz)>19/96` for real `abs(z)<=1`. No zero-free entire factor repairs the determinant mismatch. |
| Norm operator `A_N e_[q]=N(q)e_[q]` and `L=log A_N` | `Tr A_N^(-s)=Tr exp(-s L)=zeta_Q(i)(s)` in `Re(s)>1` | Spectral zeta / partition trace does not make zeta zeros eigenvalues. The resolvent of `L` is in no finite Schatten class. |
| Prime-mode Hamiltonian `h e_[pi]=log N(pi)e_[pi]` | `det(I-exp(-s h))^(-1)=zeta_Q(i)(s)` and `-zeta_K'/zeta_K=Tr[h exp(-s h)(I-exp(-s h))^(-1)]` in `Re(s)>1` | A valid Euler operator identity, but with exponential parameter dependence and reciprocal orientation. It is not the target zero-resolvent identity. |
| Mean-zero quarter-turn invariant Gaussian torus Laplacian `-Delta/(4 pi^2)` | Unitarily equivalent to `A_N`; heat trace `(Theta(t)-1)/4` | Uses denominator data and does not identify the original full numerator-kernel geometry. |
| Entire heat-integral family `J(s)` | `Xi_K(s)=1/4+s(s-1) Tr J(s)` for all complex `s` | An entire trace representation does not determine zero locations. |
| Explicit rank-one theta pencil `B(s)` on `L^2((Theta(t)-1)dt)` | `det(I-B(s))=4 Xi_K(s)` for every complex `s`, proved by the rank-one determinant formula | Nonlinear parameter dependence; not self-adjoint even on the critical line. It packages the scalar theta identity. |

The missing result is the fixed-self-adjoint resolvent identity `eq:target` in the new paper, equivalently `eq:bridge` in the review. None of the constructed candidates supplies that identity. The obstruction for `H_B` concerns that candidate and its normalization, not every possible future operator.

Reproducible finite and numerical checks: `scripts/check_constructed_operators.py` and `results/constructed-operator-checks.json`. The finite packet arithmetic is exact. Theta quadrature is a normalization diagnostic with finite cutoffs and no certified numerical error bound; the manuscript proves the identities analytically.
