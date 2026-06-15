# Claim And Dependency Table: Unified Closure-Response Equation

Source imported into the project:

- Original TeX: `/Users/socrates/projects/physics/Unified_Closure_Response_Equation_v7.tex`

Project source:

- `tex/main.tex`

## Purpose

This paper sits between the sectoral response calculus and downstream
phenomenology papers.  It states that the exact object is the full
closure-response prolongation of

```text
T_K(Sigma) = (K, Sigma')
K subsetneq Sigma subsetneq Sigma'
```

over the resolved sectors

```text
q, u, A, Theta.
```

Classical equations are treated as collapsed representatives of sector
projections, not as primitive laws.

## Main Claim Inventory

| ID | Claim | Status | Dependency |
| --- | --- | --- | --- |
| UCRE.1 | The order-`r` closure-response jet is `{T_K, R_a, H_ab, T_abc, Q_abcd, ...}` with lower-case sector indices in `{q,u,A,Theta}`. | source definition | Sectoral response calculus |
| UCRE.2 | The local response expansion is `delta T_K = R_a delta X^a + 1/2 H_ab delta X^a delta X^b + 1/6 T_abc ... + 1/24 Q_abcd ...`. | source formula | Differentiability of `T_K` in a selected response chart |
| UCRE.3 | Exact closure requires the maintained-kernel defect projection `P_K(delta T_K)=0`. | source constraint | Exact closed-state package |
| UCRE.4 | Each sector has an exact projection `Rcal_S = P_S(delta T_K)` before representative collapse. | source definition | Projection discipline |
| UCRE.5 | Metric gravity is assigned to the radial projection `Rcal_Theta`, not to isolated `H_qq`. | corrected assignment | Generalized forces / extended GR |
| UCRE.6 | Maxwell theory is the collapsed phase representative of `Rcal_A`; gauge invariance requires projected charge conservation. | theorem target / derivation added | Phase projection / exterior derivative compatibility |
| UCRE.7 | Schrodinger mechanics is the collapsed scalar transport representative of `Rcal_u`; `H_uu` must project to a positive mass/inertia metric. | theorem target / derivation added | Transport projection |
| UCRE.8 | Dirac form is conditional on a Clifford factorization of a selected response metric from `H_ab`; it is not the master equation. | theorem target / derivation added | Spinorial representative |
| UCRE.9 | `H_ThetaTheta` projects to radial susceptibility / dark closure load only as a metric-visible residual source. | theorem target / imported specialization | Dark closure load paper |
| UCRE.10 | A sector block may be assigned to classical phenomenology only if its projected operator preserves the phenomenon's variational source, symmetry, conservation law, and Green/dispersion behavior. | audit principle | CH2-to-R3 projection discipline |

## CH2-To-R3 Projection Tests

The added derivation section records four projection requirements:

1. exterior differentiation commutes with projection on phase variables;
2. projected divergence is the adjoint of projected gradient with respect to
   the pushed-forward exact measure;
3. the weak flat limit recovers the ordinary `R^3` Laplacian and Green kernel;
4. projected Hessian/response metrics keep their required sign.

These tests are the guardrails for deciding whether the response-calculus
assignments retain traditional phenomenological characteristics after
projection out of `CH^2`.

## First Formalization Targets

- Define a response chart carrying `R_a`, `H_ab`, `T_abc`, and `Q_abcd`.
- Define sector projection packets `Rcal_q`, `Rcal_u`, `Rcal_A`, and
  `Rcal_Theta`.
- Define a `ClassicalProjectionR3` structure with exterior-derivative,
  divergence-gradient, weak-Laplacian, and sign-preservation fields.
- Formalize assignment gates:
  - exact-one-form gate for conservative `q`-force;
  - positive mass-metric gate for `u`-momentum/inertia;
  - gauge-current conservation gate for `A`;
  - Poisson/Gauss/Green gate for `Theta`;
  - Clifford-factorization gate for the conditional spinorial representative.
