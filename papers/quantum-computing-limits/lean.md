# Lean Map: Quantum Computing Limits

No canonical Lean modules exist yet for this working paper. A likely future namespace is:

`Drk.Papers.QuantumComputingLimits`

## Proposed Modules

- `Drk.Papers.QuantumComputingLimits.Logical`
  - logical sectors;
  - ideal circuit evolution;
  - logical projections from hardware sectors.

- `Drk.Papers.QuantumComputingLimits.Hardware`
  - hardware composite sectors;
  - controls, environment, leakage, and measurement/readout factors;
  - hardware preserved quotients.

- `Drk.Papers.QuantumComputingLimits.Correctability`
  - logical faithfulness;
  - recovery maps;
  - correctability requires faithfulness theorem.

- `Drk.Papers.QuantumComputingLimits.Witness`
  - logical-leakage witness pairs;
  - marginal-null perturbations;
  - syndrome invisibility criteria.

- `Drk.Papers.QuantumComputingLimits.Limits`
  - quotient incompleteness;
  - accumulated ambiguity hypotheses;
  - theorem targets for scalable hardware limits.

## Shared Dependencies

- Preserved quotient and quotient-pushforward machinery.
- Effective non-unitary dynamics for non-faithfulness and reduced non-invertibility.
- Measurement/observer paper for apparatus-conditioned readout and syndrome records.
- A future formal interface to quantum error-correction conditions.

