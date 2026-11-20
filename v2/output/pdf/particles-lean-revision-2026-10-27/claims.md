# Claim ledger: revision against the existing standalone Lean

Revised October 27, 2026. This ledger supersedes the June manuscript's claim ledger, which is preserved with the original TeX and PDF in `archive/2026-10-27-before-lean-revision/`.

The formal source is `../../v2/research/particles/`, entry point `Particles.lean`. No Lean module, admitted-state predicate, dependency pin, or source manifest was changed for this manuscript revision. The original audited PDF remains frozen in that package. The revised manuscript is `tex/main.tex`, with the canonical built PDF at `pdf/main.pdf`.

## Status convention

- **Existing Lean:** a construction or identity already proved in the frozen package.
- **Algebraic consequence:** a consequence derived in the manuscript from explicitly displayed checked identities. No new Lean theorem for the reformulation is claimed.
- **Conditional algebra:** an existing theorem with explicit conditions; the paper does not assume that a physical mode satisfies those conditions.
- **Physical interpretation:** an assignment or matching target, not a proved identification.

| Revised claim | Status | Existing source and scope |
| --- | --- | --- |
| Noncompact inverse cubic; compact positive cubic | Existing Lean | `Drk/Papers/NoFreeParameters/KernelJetCarrier.lean`, `Particles/KernelAudit.lean`. The former inverse compact expression has a negative two-point Gram quadratic form. |
| Exactly ten compact cubic sections and positive feature Gram | Existing Lean | `CompactCubicSections.kernel_sections_span_eq`, `sectionSpace_finrank`; `CompactCubicQuotientMetric.feature_kernel_gram`. |
| Companion, frame, label return, and carrier return reconstructed from the original admitted state | Existing Lean | `CarriedAnchorFrame`; `Particles/ModeReconstruction.lean`. The normalized mode is equivalent to the original state; all indexed content is retained. |
| Exactly the shared U(2) preserves normalized modes under the specified component action | Existing Lean | `ModeSymmetry.split_reconstruct_iff`. Determinant equality alone is insufficient; no claim about every possible abstract action. |
| Full determinant-comparison action on the generated compact orbit | Existing Lean | `ModeOrbit.coordinatesEquiv`, `orbit_eq_range`, `orbit_minimal`, `orbit_strictly_larger`. The orbit is a proper extension, not the same normalized state space. |
| Placed charts, kernel, and indexed content transform together | Existing Lean | `ModeOrbit.act_chart`, `act_content`, `kernel_in_chart`. Compact homogeneous cubic; no noncompact U(3) invariance claimed. |
| Unique equivariant orbit successor extending the original successor | Existing Lean | `ModeOrbit.successor_unique`, `successor_extends`, `successor_equivariant`. No new physical evolution law. |
| Central Z/6Z quotient and exact covering-action kernel | Existing Lean | `RankPairQuotient`, `ProductConvention`, `ModeActionDescent`. Abstract group equivalences; no additional smooth/topological equivalence claim. |
| Charge congruence n - 2t + 3w = 0 mod 6 | Existing Lean / representation test | `ChargeDescent`, `TensorCharge`. Scalar central weights are tested on a supplied representation; explicit examples are constructed. No finite multiplet or preferred integer representative selected. |
| Hermitian label Hamiltonian H = (pi/2)iQ and exact exponential | Existing Lean | `HamiltonianReturn.hamiltonian_isHermitian`, `actual_exponential_formula`, `actual_hamiltonian_regenerated`, with actual skew return established by the construction. Pairing preservation alone supplies unitarity. |
| Degree-projection symbols b_j = binomial(3,j)y^j(1-y)^(3-j) | Existing Lean | `HilbertPolya/NativeRadialSymbol.lean`: `projection_symbol`. These come from the maintained ten-section carrier. |
| Native radial matrix C, CV = V diag(0,3,8,15), and positive weighted Gram | Existing Lean | `radialCasimir_matrix`, `radial_eigen_intertwining`, `radial_eigen_weighted_gram`, `radial_eigenvectors_det_ne_zero`. Finite formal polynomial-symbol calculation. |
| 4A^2 - I = C; AV = V diag(1/2,1,3/2,2); A*G = GA | Existing Lean | `compactRate_square`, `compactRate_intertwining`, `compactRate_weighted_adjoint`. G = diag(1,2,3,4) is the projection-rank coefficient metric, not radial L2. |
| Kernel of C is the constant-symbol channel; positive complement has dimension three and eigenvalues 3,8,15 | Algebraic consequence | Derived from the preceding exact diagonalization. Includes characteristic polynomial and finite gap. Not a physical generation count or SU(3)-invariant particle-space theorem. |
| The origin degree projection is not the zero radial channel | Existing Lean | `radialCasimir_vacuum`: C e_0 = (6,-3,0,0). The zero channel is e = (1,1,1,1), symbol 1. |
| Four radial observables persist under every event of the actual quarter-return packet | Existing Lean | `fullPacket_specification`, `quarterLabel_actual`, `projection_symbol_history`. Scope is the specified ten-probe packet/history. |
| W = exp(Theta) = cosh(r/2)^3, W(0) = 1 | Existing Lean | `DepthLaw.exponential_depth`, `massWeight_zero`, `normalized_mass_positive`, `zero_depth_not_massless`. W is termed a depth weight; no new mass law is introduced. |
| Four familiar charge values and fifteen chosen rows | Conditional arithmetic | `ChargeArithmetic`. The explicit texture and representation list are not selected by the quotient. |
| Invariant scalar map vanishes for nontrivial irreducible action | Conditional algebra | `ScalarDescent.invariant_scalar_vanishes`. Physical boundary map and representation identification remain unconstructed. |
| Color polynomial lower bound | Conditional algebra | `ColorCasimir`. Does not identify a physical Hessian or prove a Yang-Mills mass gap. |
| Schur positivity, no zero in the displayed mixed block, real null-line reflection | Conditional algebra | `ResponseAlgebra`. No physical mass, photon, Cartan-continuation, or reproductive-transport identification follows automatically. |
| Spin/statistics, baryon asymmetry, mixing angle, crossover, mass ratios, running | Physical interpretations or corrected arithmetic | `ParityAudit`, `ParameterAudit`, `ChargeArithmetic` expose the corresponding limitations. No numerical physical prediction is asserted. |

## Four central corrections

1. The compact section kernel has exponent **+3**. Its ten-dimensional section carrier is reused.
2. Hermiticity comes from the **existing skew return and its Hamiltonian**, and weighted radial Hermiticity from the **calculated finite metric and matrices**. It is not inferred from pairing preservation.
3. The radial calculation supplies **one constant zero channel and three simple positive channels**. Identification with three physical generations remains separate; no rank-three depth operator or lock-polynomial identity is assumed.
4. The exponential depth expression is a **positive weight**, equal to one at zero depth. Existing zero response is stated in the radial C operator. No shifted exponential, new defect operator, or new mass-squared law is introduced.

## Verification baseline

Recorded successful full build and axiom audit: `2026-10-27T04:19:45.406511+00:00`; 25 particle modules, 32 frozen upstream modules, 196 named particle theorems, 1,351 audited local declarations. Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.

Source digest: `69bc0d70b3f607811db9c62bc439691f932bf0796d897996a9ff4b3045b97c23`.

The source hash/import-closure verifier is rerun for this revision. A new full Lean build is unnecessary for unchanged bytes and is not claimed. Manuscript build, exact matrix transcription checks, rendered-page review, and artifact hashes are recorded in `verification/revision-2026-10-27.json`. The package's `full_paper_proved` remains false.
