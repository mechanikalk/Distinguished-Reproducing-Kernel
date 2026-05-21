# Lean Map: Measurement and Observers

No canonical Lean modules exist yet for this working paper. A likely future namespace is:

`Drk.Papers.MeasurementsObservers`

## Proposed Modules

- `Drk.Papers.MeasurementsObservers.Basic`
  - apparatus-conditioned observable families;
  - apparatus equivalence relations;
  - apparatus preserved quotients.

- `Drk.Papers.MeasurementsObservers.ReadableSectors`
  - readable sector families;
  - distinguishability, stability, and repeatability predicates;
  - repeatable readout maps.

- `Drk.Papers.MeasurementsObservers.Amplification`
  - amplification maps;
  - stable output records;
  - theorem that amplification cannot restore quotient faithfulness.

- `Drk.Papers.MeasurementsObservers.Observer`
  - observer-access maps;
  - observer record equivalence;
  - observer as downstream quotient/refinement.

- `Drk.Papers.MeasurementsObservers.BoundaryReadout`
  - boundary compression maps;
  - detector response profiles;
  - channel-resolved readout refinements.

## Shared Dependencies

- Preserved quotient and pushforward primitives from DRK/FPL common modules.
- Effective non-unitary dynamics modules for non-faithfulness and reduced non-invertibility.
- Boundary compression/refinement machinery once promoted into common form.

