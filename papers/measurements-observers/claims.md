# Claim Table: Measurement and Observers

Source TeX: `tex/main.tex`  
Review PDF: `pdf/main.pdf`

Paper: Karl J. Kreder III, "Measurement as Structured Irreversible Sector Reduction: A DRK Account of Apparatus Readout", working paper.

## Role In The FPL Graph

This working paper is the measurement extension of the effective non-unitary dynamics program. FPL and the upstream DRK interaction paper supply preserved quotients, non-faithfulness, and effective non-unitary reduction. The present paper adds the extra apparatus structure required for reduced data to become readable, repeatable, amplified measurement records.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | FPL Dependency |
| --- | --- | --- | --- | --- |
| MO.1 | Interaction can produce a non-faithful preserved quotient and effective non-unitarity at the reduced level. | Imported starting point | `PreservedQuotient.NonFaithful` | Effective non-unitary dynamics |
| MO.2 | An apparatus determines an apparatus-conditioned preserved observable family. | Defines apparatus-readable invariants | `ApparatusObservableFamily` | Preserved-information maps |
| MO.3 | The apparatus-conditioned equivalence relation yields a preserved quotient. | Builds the readout quotient | `ApparatusPreservedQuotient` | Quotient machinery |
| MO.4 | The canonical apparatus information map is quotient pushforward. | Gives reduced apparatus data | `apparatusPushforward` | Measure/pushforward API |
| MO.5 | Readable sectors are stable, distinguishable, and repeatable sector partitions. | Defines measurement-ready sector structure | `ReadableSectorFamily` | Sector partitions |
| MO.6 | A repeatable readout map supports stable sector-labeled measurement. | Core stability theorem | `readableSectors_measurementStructure` | Apparatus quotient and sectors |
| MO.7 | Amplification stabilizes reduced records but does not restore lost faithfulness. | Separates record stability from invertibility | `amplification_not_faithful` | Non-faithful quotient theorem |
| MO.8 | Measurement is readable amplified reduction. | Main structural theorem | `MeasurementProcess` | MO.2--MO.7 |
| MO.9 | Observers are downstream record-access systems, not primitive sources of reduction. | Places observer structure after apparatus records | `ObserverAccessQuotient` | Stable output records |
| MO.10 | Boundary compression and channel-resolved detector profiles realize geometric readout. | Connects abstract readout to DRK geometry | `BoundaryReadoutProfile` | Boundary compression/refinement |

## Open Formalization Problems

- Derive apparatus-conditioned observables from exact-closure-compatible interactions rather than assuming them abstractly.
- Prove readable-sector stability in the relevant geometric categories.
- Formalize amplification maps as record-stabilizing quotients.
- Derive the Born-type sector weight law from normalized overlap and apparatus-compatible sector partitions.

