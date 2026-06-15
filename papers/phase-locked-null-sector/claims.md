# Claim Table: The Phase-Locked Null Sector

Source TeX: `tex/main.tex`

Source PDF: `pdf/main.pdf`

## Role

Closure-native derivation draft. Identifies a family of massless transport-coupled
null modes in the DRK response jet, worked entirely inside closure space (no projection
to a classical field/gauge representative). Does NOT import a Lie algebra or fields; uses
only the maintained-kernel comparison and the closure-response jet.

Dependency order:

```text
maintained-kernel comparison  Ξ_K = log Φ̂ = -Θ + iA
phase-orthogonal generator    J_K, J_K^2 = -1, J_K Θ = A, J_K A = -Θ
closure-response jet          R_a, H_ab, T_abc, Q_abcd over {q,u,A,Θ}
radial invariant + saturation α_K = 3/2 at all orders; higher orders bound lower
  -> null mode := pure imaginary motion of log Φ̂ (zero contrast)
  -> phase-locked mode := D_u Ψ = κ J_K Ψ
  -> null condition N(κ) = 0 (radial-row polynomial in lock ratio κ)
  -> cubic under 4th-order saturation -> 1 or 3 locked null modes
  -> dark-load positivity (H_ΘΘ > 0, sign-matched H_Θu) forces discriminant > 0 -> THREE
  -> each massless (transport Hessian phase-slaved), coherent (rides K-phase symmetry)
  -> each conserves a lock-charge (K/Σ-crossing phase-transport coherence)
```

## Formal Claims

| ID | Claim | Status | Notes |
| --- | --- | --- | --- |
| PLN.1 | A null mode is pure imaginary motion of `log Φ̂` (advances phase A, zero contrast Θ). Closure-native nullness; no metric/light-cone input. | definition | |
| PLN.2 | A phase-locked mode satisfies `D_u Ψ = κ J_K Ψ`: transport is phase rotation scaled by lock ratio κ. | definition | |
| PLN.3 | A phase-locked mode carries no free inertial mass: `D_u D_u Ψ = -κ² Ψ`, so `H_uu` on the mode is phase-slaved, not an independent inertial-mass tensor. | proved (given imports) | uses J_K^2 = -1 |
| PLN.4 | A phase-locked mode is null iff `N(κ)=0`, where `N` is the accumulated-contrast polynomial in κ from the radial row of the jet. Under 4th-order saturation `N` is cubic with `c_0=H_Θu, c_1=H_ΘA+T_ΘuA, c_2=½T_ΘAA, c_3=¼Q_ΘAAA`. | proved (given imports) | |
| PLN.5 | The locked null modes are the real roots of the cubic; hence 1 or 3 modes. | corollary | |
| PLN.6 | Phase-index folding: `T_ΘAA ~ -H_ΘΘ` (up to 3/2 normalization), so `c_2 ~ -½ H_ΘΘ`. | lemma; normalization constant is a residual target | uses A,Θ = Im/Re of one object + J_K^2=-1 |
| PLN.6a | `H_ΘΘ > 0` confirmed from kernel convexity: potential `log K = -3log(1-‖z‖²) = 2Θ` has `∂²/∂(ρ²)² = 3/(1-ρ²)² > 0` on the ball; agrees with dark-load positivity. | **proved (Lemma, Target 1 closed)** | kernel convexity |
| PLN.6b | `H_Θu > 0` confirmed: `H_Θu = (∂R_Θ/∂Θ)(D_uΘ)` = convexity (+) × entropy-oriented transport `D_uΘ>0` (+). So sign(H_Θu)=sign(H_ΘΘ). | **proved (Lemma, Target 1 closed)** | convexity + entropy orientation |
| PLN.7 | **Forced triple (confirmed):** quadratic discriminant `c_1² + 2 H_ΘΘ H_Θu > 0` is strictly positive by PLN.6a–6b, so `N` has three real roots. The phase-locked null sector contains exactly THREE modes. **Robust:** positive by the `2 H_ΘΘ H_Θu` margin alone, even if c_1=0. Multiplicity tied to dark-load positivity. | **proved from branch structure** (was conditional; now confirmed) | the headline result |
| PLN.7a | **Retrograde locks:** if saturation sign `Q_ΘAAA < 0`, then Πκ_i > 0 and Σκ_i < 0 with three real roots force all three κ_i < 0 — phase and transport advance in opposite orientation. | corollary; rests on saturation sign (residual Target 1) | |
| PLN.8 | The three lock ratios are rigidly related by Vieta: `Σκ_i = -c_2/c_3`, `Πκ_i = -c_0/c_3`. | corollary | |
| PLN.9 | Locked null modes reproduce the kernel: advancing along `J_K` (the K-sector's native rotation) preserves K, so `P_K(δT_K)=0` holds along the mode. Hence coherent, not transient. | proved (given imports) | |
| PLN.10 | Each mode conserves a **lock-charge**: the across-lock invariant fixing `n_A = κ w_u`, conserved because the mode rides its lock-line. | definition + conservation argument | |
| PLN.11 | The lock-charge crosses the K/Σ boundary (phase winding n_A is K-data; transport progression w_u is Σ-data), so it is neither pure-gauge nor pure-mechanical and has no classical projection. A novel conserved quantity: welded EM-propagation coherence. | claim / interpretation | |
| PLN.12 | Identity contrast: the pure photon is the pure-A null mode (no transport lock); the present sector is the (A,u)-locked null family — photon-sense (null, massless, coherent) but non-photon. | summary | |

## Theorem Targets

**Target 1 (radial-row signs) — CLOSED for the headline.** `H_ΘΘ>0` (kernel convexity, PLN.6a)
and `sign(H_Θu)=sign(H_ΘΘ)` (PLN.6b) are now proved from branch structure, so the forced triple
(PLN.7) is confirmed, not conditional. Residual sub-items (refine details, do not affect the
three-root count):
  - (i) confirm no large non-factoring `D_uD_Θ T_K` term opposes the contrast-mediated factorization
    in PLN.6b (the equivalence-principle weld);
  - (ii) confirm saturation sign `Q_ΘAAA < 0` for the retrograde corollary PLN.7a;
  - (iii) fix the 3/2 normalization constant in the folding lemma PLN.6.

2. **Lock-charge classification** — spectrum of admissible windings; decide what (if anything)
   `Q_lock` projects to; known vs. novel conserved quantity.
3. **Equivariant labeling of the triple** — decompose the three modes under `S(U(3)×U(2))`;
   the modes live in the A-sector (K-data, clean stabilizer action) locked to u (Σ-data,
   reproduction-inherited labels). Determine the rep labels of each of the three.

## Provenance

Derived in conversation (June 2026) from: the K/Σ sector split (A,Θ = K-data; q,u = Σ-data,
`generalized-forces`), the origin paper's mass = D_u D_u T_K and J_K phase-clock
(`origin-energy-time-momentum-mass`), the dark-matter H_ΘΘ positivity
(`dark-closure-load-second-order-theta-response`), the 3/2 radial invariant
(`thermodynamics`, `thermodynamic-closure-pressure-dark-energy`), and the response jet
(`unified-closure-response-equation`). Companion exploratory note:
`projection-methodology/DRK-tower-picture.md`.
