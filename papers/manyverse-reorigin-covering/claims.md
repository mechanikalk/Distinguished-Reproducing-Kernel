# Claim Table: Manyverse Reorigin Covering

Source TeX: `tex/main.tex`

Source PDF: `pdf/manyverse_from_drk.pdf`

## Role

This is Stage 2 of the downstream cosmology sequence.  Its job is to turn the
single-branch death/boundary-load result into a global covering model before
the inflation-gate paper isolates the reset mechanism.

Dependency order:

```text
FPL exact closed-state data
-> thermodynamic zero-response obstruction package
-> metric branch death obstruction
-> persistent reorigin nodes
-> finite-multiplicity radiation/contact cover
-> covering-rather-than-packing corollary
-> S3 gate interface
-> CMB-imprint conjecture
```

## Source Sync

The user-provided update
`/Users/socrates/projects/physics/Manyverse_From_DRK (1).tex` is
content-identical to `/Users/socrates/projects/physics/Manyverse_From_DRK.tex`.
The FPL source keeps the already-added integration fixes and should be treated
as the active copy for refinement.

## Formal Claims

| ID | Claim | Status | Lean target |
| --- | --- | --- | --- |
| MV.1 | Exact closure, normalized overlap/contrast, and the realized `CH^2` branch are imported from the FPL theorem spine. | imported | FPL selection modules |
| MV.2 | Thermodynamic zero-response and metric-branch death are imported from Stage 1 rather than reproved in the final version. | imported / needs text refactor | `Drk.Papers.Cosmology.BoundaryLoad` |
| MV.3 | A metric-resolved branch carries metric, radiation/null, and finite-time massive/timelike data. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.4 | A persistent reorigin node emits a sequence of metric branches from the same closure locus. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.5 | A Manyverse node set is locally finite above the chosen branch-load threshold. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.6 | Radiation/contact support fields form a no-nothingness cover when their total support is positive on the closure domain. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.7 | Finite overlap multiplicity uniformly bounds the number of active contributors at each point. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.8 | Persistent reorigin plus finite-multiplicity covering avoids terminal null gaps and hard frontier-instantiation requirements. | lemma in paper | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.9 | Exact closure requires covering, not rigid close-packing or an exact lattice; regular lattices become special symmetric cases. | corollary / proposition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.10 | The `S^3`-only gate maps external radiation/contact support into boundary/contact load without direct photon inheritance. | postulate and proposition | `Drk.Papers.Cosmology.S3Gate` |
| MV.11 | The boundary/contact load formula is imported from Stage 1 as motivation for the gate scale. | imported | `Drk.Papers.Cosmology.BoundaryLoad` |
| MV.12 | Admissible Manyverse geometries are conjecturally locally finite finite-multiplicity radiation/contact covers. | conjecture | prose / later formal model |
| MV.13 | Low angular moments of the external overlap field may survive the gate as boundary-load anisotropy. | postulate | phenomenology layer |
| MV.14 | Low-multipole CMB residuals may contain a compressed imprint of the local reorigin neighborhood. | conjecture | phenomenology layer |

## Publishability Goals

Stage 2 should be rewritten in FPL/thermodynamics style after Stage 1 is
stable:

- open with imported exact closed-state and metric-death interfaces;
- define node, generation, support, positive cover, and finite multiplicity
  before physical narrative;
- prove the finite cover lemma in the finite setting first;
- make covering-rather-than-packing a mathematical corollary;
- move rhythmic recurrence and `S^3` gate language into a secondary structure
  section;
- keep the CMB-imprint material as a final conjectural/phenomenological layer.

## Lean First Pass

Start with MV.4-MV.9:

- finite node and generation index types;
- active support predicate over a finite domain;
- positive-cover condition;
- finite overlap multiplicity;
- no-null-gap lemma;
- no-infinite-pile-up lemma;
- covering-rather-than-packing corollary.

Treat MV.10-MV.14 as interfaces or prose until the core cover lemmas are
formalized.
