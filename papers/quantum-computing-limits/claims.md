# Claim Table: Quantum Computing Limits

Source TeX: `tex/outline.tex`  
Review PDF: `pdf/outline.pdf`

Paper: Karl J. Kreder III, "Irreversible Sector Reduction and Limits of Quantum Computation: From Ideal Unitary Circuits to Hardware-Level Preserved Quotients", outline-stage working paper.

## Role In The FPL Graph

This working paper applies the preserved-quotient framework to quantum computation. The paper separates ideal logical unitarity from hardware-level dynamics involving controls, leakage, environment, and readout. Its central formal question is whether the hardware preserved quotient remains faithful to the logical information required for fault-tolerant recovery.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | FPL Dependency |
| --- | --- | --- | --- | --- |
| QCL.1 | A circuit model defines a faithful target evolution on a logical sector. | Imports ideal logical computation | `LogicalSector`, `IdealCircuitEvolution` | None beyond abstract state/evolution API |
| QCL.2 | A hardware implementation embeds the logical sector into a larger composite reproducing structure. | Adds controls, environment, leakage, and readout | `HardwareCompositeSector` | Composite reproducing structures |
| QCL.3 | Hardware interactions define a preserved quotient over the full hardware sector. | Moves from unitary idealization to preserved data | `HardwarePreservedQuotient` | Preserved-information maps |
| QCL.4 | Correctability requires logical faithfulness of the preserved hardware quotient. | Links quotient theory to recovery maps | `correctability_requires_logicalFaithfulness` | Quotient faithfulness |
| QCL.5 | Distinct logical-relevant histories can induce identical preserved syndrome and output data. | Defines unrecoverable ambiguity | `NonFaithfulHardwareLoss` | Non-faithful quotient theorem |
| QCL.6 | A recovery depending only on preserved data cannot correct non-faithful logical loss. | No-go theorem for quotient-incomplete hardware data | `recovery_impossible_of_nonFaithfulHardware` | QCL.4--QCL.5 |
| QCL.7 | Marginal-null joint perturbations can be invisible to syndrome maps while remaining visible to joint observables. | Supplies a witness model | `MarginalNullHardwareWitness` | Marginal-null witness machinery |
| QCL.8 | Hardware quotient incompleteness can impose scalable computation limits unless refined signatures are engineered. | Main limit theorem target | `limit_from_hardwareQuotientIncompleteness` | Accumulation model still needed |

## Open Formalization Problems

- Compare logical faithfulness with standard quantum error-correction correctability conditions.
- Build a minimal hardware witness model that includes leakage and joint perturbations.
- State an accumulation theorem without overclaiming a universal bound on all quantum computers.
- Map the framework to concrete superconducting, ion-trap, or photonic platforms.

