# Claim Table: Simulation Logicality And The Paradox Test

Source TeX: `tex/main.tex`

Paper: Karl J. Kreder III, "Simulation Logicality and the Paradox Test /
Base Reality, Admissible Worlds, and Logical Artifacts", standalone note on
logicality constraints for simulation theory.

## Role In The FPL Graph

This manuscript extends the logicality, CH2-admissibility, and sectoral
complexity sequence into simulation theory.  It does not claim that simulation
is impossible.  It claims that any simulation with reality-value must be
admissibly realized inside a base domain, and any logical simulation must
reproduce the logicality of that base domain.

The main diagnostic is the Paradox Test.  A perfect logical simulation cannot
be detected by paradox because it preserves admissibility and reproduction.
A genuine observed paradox, if such an event occurred, would therefore be
evidence of simulation-layer or presentation-layer failure rather than a
failure of base logicality.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | Dependency |
| --- | --- | --- | --- | --- |
| SIM.1 | A base reality is a realized domain with admissible states, admissible transitions, and reproduction of admissibility. | Base interface | `BaseReality` | LIT.17-LIT.18 |
| SIM.2 | A simulated world has simulated states, transitions, observations, and a realization map into a base reality. | Simulation interface | `SimulatedWorld` | SIM.1 |
| SIM.3 | A logical simulation represents simulated admissible states/transitions by admissible base states/transitions and preserves typing. | Logical simulation definition | `LogicalSimulation` | SIM.1-SIM.2 |
| SIM.4 | A pure formal simulation is syntax before admissible base realization. | No free syntax distinction | `PureFormalSimulation` | CH2M.1-CH2M.4 |
| SIM.5 | If a simulation has reality-value, its states and transitions are subordinate to base admissibility. | Simulation Subordination Lemma | `simulation_subordination` | SIM.1-SIM.4 |
| SIM.6 | A logical simulation realized in a logical base reality preserves simulated admissibility and reproduction. | Simulation Logicality Theorem | `simulation_logicality` | SIM.3, SIM.5 |
| SIM.7 | A faithful logical simulation cannot contain genuine paradox. | No paradox in faithful simulation | `logicalSimulation_no_genuineParadox` | SIM.6 |
| SIM.8 | If a simulation has no admissible realization, it has no reality-value; if realized, it is inside base reality. | No Free Simulation | `no_free_simulation` | SIM.4-SIM.5 |
| SIM.9 | A simulation cannot simulate away the reality of the substrate that realizes it. | Substrate Non-Erasure | `substrate_nonErasure` | SIM.8 |
| SIM.10 | The framework does not prove that we are not in a simulation. | Scope guardrail | prose / optional theorem | SIM.8 |
| SIM.11 | A genuine observed paradox is co-realized `A` and `not A` under the same admissible typing. | Strict paradox definition | `GenuineObservedParadox` | LIT.8, CH2M.10 |
| SIM.12 | Logical base reality contains no genuine observed paradox. | Base Paradox Exclusion | `base_no_genuineParadox` | SIM.1, LIT.18 |
| SIM.13 | If a genuine observed paradox occurs and base reality is logical, the observed world is not a faithful base-level presentation. | Paradox Test | `paradox_test` | SIM.11-SIM.12 |
| SIM.14 | Genuine paradox is evidence of simulation-layer or presentation-layer failure, not base failure. | Artifact corollary | `paradox_artifact_not_baseFailure` | SIM.13 |
| SIM.15 | A perfect logical simulation preserves all relevant admissible states, transitions, observations, and value-domain relations. | Perfect simulation definition | `PerfectLogicalSimulation` | SIM.3 |
| SIM.16 | A perfect logical simulation cannot be distinguished from base reality by the Paradox Test. | Paradox Indistinguishability | `paradox_indistinguishability` | SIM.7, SIM.15 |
| SIM.17 | Simulation theory is not disproved; it is typed by logicality. | Simulation not disproved | `simulation_not_disproved` | SIM.16 |
| SIM.18 | Exact simulation cost is the sectoral entropy cost of the base realization preserving the simulated world. | Complexity bridge | `ExactSimulationCost` | SEC.10, SEC.21 |
| SIM.19 | Under monotonicity of sectoral complexity, perfect simulation must pay at least the preserved complexity of the world simulated. | No Free Exact Simulation | `no_free_exact_simulation` | SIM.18, SEC.23 |
| SIM.20 | A logical simulation mirrors base reality; a paradox exposes the mirror. | Capstone slogan | prose theorem / final corollary | SIM.6, SIM.13 |

## Proof Structure

1. Define base reality as a logical/reproducing realized domain.
2. Define simulated worlds and realization maps into a base domain.
3. Define logical simulation as preservation of admissible states,
   transitions, reproduction, and observation typing.
4. Prove Simulation Subordination: reality-value for simulation requires base
   admissible realization.
5. Prove Simulation Logicality: logical simulations inherit and reproduce
   base logicality through the realization map.
6. Derive that faithful logical simulations cannot contain genuine paradox.
7. Prove No Free Simulation: unrealized simulations are syntax; realized
   simulations are inside base reality.
8. Define genuine observed paradox strictly as co-realized contradiction under
   one admissible typing.
9. Prove Base Paradox Exclusion from logicality.
10. Prove the Paradox Test: genuine observed paradox implies non-faithful
    presentation of base reality.
11. Define perfect logical simulation.
12. Prove Paradox Indistinguishability: perfect simulations cannot be detected
    by paradox.
13. Add sectoral complexity: exact simulations pay admissible realization
    cost.

## Formalization Guardrails

- Do not encode "we are not in a simulation."  The paper explicitly denies
  that this follows.
- Keep "observed paradox" strict.  It is not confusion, approximation
  breakdown, quantum contextuality, or counterintuitive mathematics.
- The Paradox Test is diagnostic, not a complete epistemology of simulation.
  A genuine paradox would show presentation failure; it would not identify the
  simulator.
- Keep pure formal simulation distinct from physically/logically realized
  simulation.
- Perfect logical simulation should remain possible in the framework.
- The exact simulation cost theorem requires a monotonicity assumption for
  sectoral complexity.  Do not hide that assumption.
- Treat base reality as logical by the previous existence-implies-logicality
  result, not by an independent axiom whenever possible.

## Open Formalization Problems

- Decide whether simulated worlds should be encoded as structures over their
  own state type plus realization maps, or as interpreted subdomains of base
  reality.
- Decide how to represent observations: as predicates on states, functions to
  reports, or typed events.
- Decide whether `GenuineObservedParadox` should be a proposition over claims,
  observations, or realized events.
- Connect `PerfectLogicalSimulation` to a category-like faithful functor only
  if the simple map-based interface becomes too weak.
- Reuse the sectoral complexity paper for exact simulation cost after the
  `CH2Complexity` interface stabilizes.
