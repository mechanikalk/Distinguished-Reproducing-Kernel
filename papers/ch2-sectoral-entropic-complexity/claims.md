# Claim Table: Sectoral Entropic Complexity In CH2

Source TeX: `tex/main.tex`

Paper: Karl J. Kreder III, "Sectoral Entropic Complexity in CH2 /
Mathematical Composition, Geodesics, and Intrinsic Work", standalone note on
complexity after CH2-admissible mathematical existence.

## Role In The FPL Graph

This manuscript extends the CH2-admissibility-of-mathematics paper.  The
previous paper states that authoritative mathematics exists only by
CH2-admissible interpretation.  This paper adds the next invariant:
complexity is not syntactic length or formal size, but the entropy cost of
the sectoral CH2 realization in which the mathematical construction exists.

The paper introduces sectors, sectoral entropy densities, admissible geodesic
paths, sectoral composition diagrams, and a CH2-complexity functional defined
as an infimum over admissible decompositions.  It then applies the framework
to syntactic complexity, infinity, proof, computation, and PoEM/proof-of-work
consensus.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | Dependency |
| --- | --- | --- | --- | --- |
| SEC.1 | A formal presentation is a syntactic description of a construction, not the construction itself. | Separates syntax from realized object | `FormalPresentation` | CH2M.1 |
| SEC.2 | A CH2-admissible construction admits a structure-preserving interpretation into the admissible CH2 class. | Imports mathematical existence | `CH2AdmissibleConstruction` | CH2M.6-CH2M.8 |
| SEC.3 | Intrinsic complexity is assigned to the admissible construction, not to a chosen presentation. | Defines target invariant | `IntrinsicComplexity` | SEC.1-SEC.2 |
| SEC.4 | If a construction has no CH2-admissible interpretation, it has no intrinsic CH2-complexity. | Existence precedes complexity | `existence_precedes_complexity` | SEC.2-SEC.3 |
| SEC.5 | Presentation cost is not intrinsic unless proved invariant under admissible realization. | Guardrail for classical measures | `presentationCost_not_intrinsic` | SEC.3 |
| SEC.6 | A sector carries an admissible state class, geodesic/transport class, entropy density, and interface rules. | Sector interface | `CH2Sector` | DRK/FPL branch data |
| SEC.7 | A sectoral geodesic has entropy cost given by an entropy-density-weighted CH2 length integral. | Core cost primitive | `sectoralGeodesicCost` | SEC.6 |
| SEC.8 | A sectoral composition diagram realizes a construction by assigning compositional edges to sectors and geodesic paths. | Decomposition data | `SectoralCompositionDiagram` | SEC.6-SEC.7 |
| SEC.9 | Diagram cost is edge entropy plus interface/bridge cost. | Diagram cost functional | `diagramCost` | SEC.7-SEC.8 |
| SEC.10 | CH2-complexity is the infimum of diagram costs over admissible sectoral diagrams. | Main definition | `CH2Complexity` | SEC.8-SEC.9 |
| SEC.11 | If admissible diagrams are nonempty and have well-defined costs, CH2-complexity is a well-defined extended nonnegative number. | Sectoral Entropic Complexity Principle | `sectoral_entropic_complexity` | SEC.10 |
| SEC.12 | CH2-complexity is finite iff there is a finite-cost sectoral realization. | Finiteness criterion | `complexity_finite_iff_finiteCostDiagram` | SEC.10-SEC.11 |
| SEC.13 | Formally isomorphic constructions can have different intrinsic complexities if realized in different sectors. | Sector determines complexity | `sector_determines_complexity` | SEC.6-SEC.10 |
| SEC.14 | Complexity is subadditive under admissible composition, up to bridge cost. | Composition theorem | `complexity_subadditive_comp` | SEC.8-SEC.10 |
| SEC.15 | The cheapest admissible sectoral decomposition controls complexity. | Decomposition principle | `complexity_inf_decomposition` | SEC.10 |
| SEC.16 | Syntactic length alone is not intrinsic when equivalent presentations have different lengths. | Syntactic length theorem | `syntacticLength_not_intrinsic` | SEC.1-SEC.3 |
| SEC.17 | A cusp ray with exponentially decaying entropy density has finite entropy cost. | Infinity compression lemma | `cuspRay_entropy_finite` | SEC.7 |
| SEC.18 | A syntactically infinite construction can have finite intrinsic complexity if realized as finite-entropy boundary compression. | Infinite syntax corollary | `infiniteSyntax_finiteComplexity` | SEC.17 |
| SEC.19 | Hilbert's hotel is remeasured as finite weighted cusp shift rather than flat occupancy cost. | Infinity example | `hilbertHotel_sectoralCost` | SEC.18 |
| SEC.20 | Gabriel-type horns are governed by cusp-end entropy rather than Euclidean surface presentation. | Boundary example | `gabrielHorn_sectoralCost` | SEC.18 |
| SEC.21 | A work-realized computation derives transition complexity from the admissible work witness. | PoEM bridge | `workRealized_complexity` | SEC.10 |
| SEC.22 | PoEM/proof-of-work consensus should be measured by witness-complete sectoral entropy, not message-complete syntax. | Consensus bridge | `poem_pow_witnessComplexity` | SEC.21 |
| SEC.23 | Mathematical complexity is sectoral entropy in CH2. | Capstone theorem/slogan | prose theorem / `math_complexity_sectoral_entropy` | SEC.10-SEC.22 |

## Proof Structure

1. Import the CH2-admissibility thesis: authoritative mathematics exists only
   by CH2-admissible interpretation.
2. Separate formal presentations from admissible constructions.
3. Define intrinsic complexity as invariant under admissible equivalence.
4. Prove that existence precedes complexity.
5. Define CH2 sectors with admissible states, transport paths, entropy
   densities, and interface rules.
6. Define entropy cost of an admissible sectoral geodesic.
7. Define sectoral composition diagrams and bridge/interface costs.
8. Define CH2-complexity as the infimum of admissible diagram costs.
9. Prove the Sectoral Entropic Complexity Principle.
10. Prove that sectors determine complexity, so syntactically similar
    constructions can differ intrinsically.
11. Prove compositional subadditivity and the decomposition principle.
12. Prove syntactic length is not intrinsic.
13. Treat infinity as finite sectoral cost under exponential cusp decay.
14. Apply the finite-cost result to Hilbert's hotel and Gabriel-type horns.
15. Extend the framework to work-realized computation and PoEM/proof-of-work
    witness complexity.

## Formalization Guardrails

- Keep the theorem conditional on the CH2-admissibility thesis.  Do not encode
  "all complexity is CH2 entropy" as an unconditional statement in Lean.
- Distinguish presentation measures from intrinsic measures.  Classical
  complexity theory remains valid as a sectoral or presentation-relative
  theory.
- Use extended nonnegative reals for early definitions; finite complexity
  should be a theorem, not baked into the definition.
- Do not assume all sectors have the same entropy density.  The main point is
  that sector placement matters.
- Keep bridge costs explicit.  Composition across sector boundaries can carry
  nontrivial coupling entropy.
- Do not require every realization path to be a literal geodesic in the first
  formal pass.  Use a generic admissible transport path, then specialize to
  geodesics where DRK/FPL geometry supplies them.
- Treat Hilbert's hotel and Gabriel's horn as mathematical equivalents in a
  cusp/boundary-compression sector, not as claims that the original flat
  presentations literally live unchanged inside CH2.
- For PoEM/proof-of-work, make the witness predicate explicit.  The transition
  cost belongs to the admissible work witness, not to arbitrary message count.

## Open Formalization Problems

- Decide whether `CH2Sector` should be a structure over a common carrier or a
  family of subtypes of a realized CH2 branch.
- Decide whether entropy density should be a function into `ENNReal` from the
  start.
- Decide how to encode bridge/interface cost for diagrams without importing a
  heavy category-theory library too early.
- Decide whether finite/counted diagrams should be represented by finite
  graphs first, with controlled countable diagrams added later.
- Connect exponential cusp estimates to whatever analysis library is available
  after the paper spine is stable.
