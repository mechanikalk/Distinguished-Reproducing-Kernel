# Claim Table: Bell, Coupled Systems, and Experimental Verification

Source TeX: `tex/outline.tex`  
Review PDF: `pdf/outline.pdf`

Paper: Karl J. Kreder III, "Bell Inequality, Coupled Systems, and Experimental Verification: Joint Signatures of Irreversible Sector Reduction", outline-stage working paper.

## Role In The FPL Graph

This working paper applies the preserved-quotient program to Bell-type coupled systems and experimental verification. The paper does not treat DRK sector reduction as a local hidden-variable theory. Instead, it studies when subsystem-readable data are incomplete for the setting-conditioned joint information amplified by a Bell or coincidence experiment.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | FPL Dependency |
| --- | --- | --- | --- | --- |
| BCE.1 | Additive subsystem observables can miss marginal-null joint perturbations. | Imports the core joint-witness mechanism | `marginalNull_not_seen_by_additiveSubsystems` | Marginal-null witness family |
| BCE.2 | Bell-type correlations require setting-conditioned joint sector data. | Places Bell data in joint preserved signatures | `BellSettingJointSignature` | Preserved quotients and sectors |
| BCE.3 | Non-faithfulness of local reduction means Bell data need not factor through faithful localized subsystem ontology. | Interprets local incompleteness | `localReduction_nonFaithful_for_Bell` | Non-faithful quotient theorem |
| BCE.4 | Each detector-setting pair defines an apparatus-conditioned quotient. | Formalizes setting dependence | `SettingConditionedPreservedQuotient` | Measurement paper |
| BCE.5 | Coincidence counts are amplified records of joint sector weights. | Links sectors to experimental counts | `CoincidenceSectorWeights` | Apparatus amplification |
| BCE.6 | CHSH correlators are functions of setting-conditioned sector weights. | Connects quotient weights to Bell statistics | `CHSHCorrelator` | Basic finite sums/probabilities |
| BCE.7 | An off-path perturbator tests quotient completeness when local singles remain stable but joint observables change. | Experimental refinement criterion | `OffPathRefinementWitness` | Boundary/refinement machinery |
| BCE.8 | The signature `Delta N_A approx 0`, `Delta N_B approx 0`, `Delta J != 0` witnesses local-stability with joint-sensitivity. | Main experimental target | `localStable_jointSensitive_signature` | BCE.4--BCE.7 |
| BCE.9 | A no-signaling theorem should be stated separately from quotient completeness. | Keeps interpretation constrained | `BellNoSignaling` | Operational marginal constraints |

## Open Formalization Problems

- Prove the marginal-null Bell witness with explicit setting dependence.
- Model off-path perturbators as boundary-condition refinements of joint signatures.
- State a clean no-signaling theorem inside the quotient language.
- Specify statistical thresholds and controls for genuine joint-only effects.
- Keep the formal statement distinct from hidden-variable reconstruction.

