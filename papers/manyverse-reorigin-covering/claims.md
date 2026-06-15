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
-> admissible reorigin windows and active contributors
-> normalized overlap weights and global unit projection
-> covering-rather-than-packing corollary
-> S3 photon-isolating gate interface
-> shared projected branch-background coupling Gbar_K in a fixed reclosure class
-> low-mode boundary-memory interface
-> conditional CMB residual conjecture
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
| MV.1 | Exact closure is imported in FPL form `T_K(Sigma)=(K,Sigma')` with `K` properly contained in `Sigma'`, together with normalized overlap/contrast and the realized `CH^2` branch. | imported | FPL selection modules |
| MV.2 | Thermodynamic zero-response, metric-branch death, boundary/contact reclosure, projected `Gbar_K`, reclosure-invariant load normalization, and exact single-branch unit projection are imported from Stage 1. | imported | `Drk.Papers.Cosmology.BoundaryLoad` |
| MV.3 | A metric-resolved branch carries metric, radiation/null, and finite-time massive/timelike data. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.4 | A persistent reorigin node emits a sequence of metric branches from the same closure locus. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.5 | A Manyverse node set is locally finite above the chosen branch-load threshold. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.6 | Radiation/contact support fields form a threshold no-null-gap cover when timing-compatible active contributors exceed the closure threshold on the closure domain and admissible time window. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.6a | Active contributors are exactly those support fields whose admissible reorigin windows contain the test time and whose local support is positive. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.7 | Finite overlap multiplicity uniformly bounds the number of timing-compatible active contributors at each point. | definition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.7a | Normalized overlap weights are obtained by dividing each active support field by total active support; they are finite, nonnegative, and sum to one. | theorem target | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.7b | A threshold-supported, timing-compatible, finite-multiplicity reorigin cover equipped with normalized overlap weights is globally unit-projecting. | theorem target | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.8 | Persistent reorigin plus threshold support, finite multiplicity, timing compatibility, and global unit projection avoids terminal null gaps, infinite pile-up, mass loss, double counting, and hard frontier-instantiation requirements. | theorem target | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.8a | Non-unit manyverse absorption is not an admissible exact complete-branch reclosure law; it can only describe a partial target or an inadmissible accounting rule. | corollary | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.8b | In a fixed reclosure-invariant class, complete branches share the same exact closure law, realized `CH^2` geometry, invariant contact/Planck unit, projected branch-background coupling `Gbar_K`, and complete branch mass-energy. | corollary | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.9 | Exact closure requires covering, not rigid close-packing or an exact lattice; regular lattices become special symmetric cases. | corollary / proposition | `Drk.Papers.Cosmology.ReoriginCover` |
| MV.10 | The `S^3`-only gate is a photon-isolating interface: it maps external support data to boundary/contact load and has zero internal photon-inheritance channel during the gate. | definition / postulate / proposition | `Drk.Papers.Cosmology.S3Gate` |
| MV.10a | Gate input data consist of total active support, normalized overlap weights, and optional external angular overlap data. | definition | `Drk.Papers.Cosmology.S3Gate` |
| MV.10b | A low-mode boundary projection may map external angular overlap to compressed boundary-load anisotropy, but not to internal newborn radiation. | interface postulate | `Drk.Papers.Cosmology.S3Gate` |
| MV.11 | The boundary/contact load formula is imported from Stage 1 as motivation for the gate scale. | imported | `Drk.Papers.Cosmology.BoundaryLoad` |
| MV.12 | Admissible Manyverse geometries are conjecturally locally finite, timing-compatible, threshold-supported, finite-multiplicity radiation/contact covers with normalized global unit projection. | conjecture | prose / later formal model |
| MV.13 | Low angular moments of the external overlap field may survive only through boundary-load anisotropy after a gate projection. | postulate | phenomenology layer |
| MV.14 | Low-multipole CMB residuals may contain a compressed imprint of the local reorigin neighborhood only conditionally on a gate-to-boundary projection and branch-internal transfer map. | conditional conjecture | phenomenology layer |

## Current Manuscript State

Stage 2 has been rewritten in FPL/thermodynamics style:

- the opening imports exact closed-state, metric-death, finite-boundary-load,
  reclosure-invariant load-normalization, and unit-projection interfaces;
- node, generation, support, threshold cover, active contributors, admissible
  windows, and finite multiplicity are defined before the physical narrative;
- normalized overlap weights give global unit projection in the finite setting;
- the shared projected branch-background coupling `Gbar_K` is imported from
  Stage 1 as part of the fixed reclosure-invariant class data;
- non-unit manyverse absorption is a corollary rejected for exact
  complete-branch reclosure;
- covering-rather-than-packing is stated as a mathematical consequence;
- rhythmic recurrence and the `S^3` photon-isolating gate sit in secondary
  interface sections;
- gate-to-boundary projection is separated from any CMB residual model;
- the CMB-imprint material is conditional phenomenology, not part of the core
  cover theorem.
- Lean formalization targets have been removed from the manuscript and are
  tracked in `lean.md`.

Remaining publishability goals are to formalize the finite cover spine, decide
how much of the `S^3` gate should be imported from the inflation paper, and
eventually replace the phenomenological residual model with a quantitative
post-Inflation-gate transfer calculation.

## Lean First Pass

Start with MV.4-MV.9:

- finite node and generation index types;
- active support predicate over a finite domain;
- admissible time windows and active contributor sets;
- threshold-cover condition;
- finite overlap multiplicity;
- normalized overlap weights;
- global unit-projection theorem;
- no-null-gap lemma;
- no-infinite-pile-up lemma;
- no-fractional-absorption corollary;
- covering-rather-than-packing corollary.

Then add the MV.10 interface stubs:

- abstract `S^3` gate interface with `gamma_new = 0` during the gate;
- low-mode projection and CMB transfer as later interface data, not cover
  theorems.

Treat MV.10-MV.14 as interfaces or prose until the core cover lemmas are
formalized.
