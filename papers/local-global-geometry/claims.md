# Claim Table: Local Evolution And Global Consistency

Source TeX: `tex/main.tex`

Paper: Karl J. Kreder III, "Local Evolution and Global Consistency: A Descent
Theorem for Geometry", upstream mathematical manuscript.

## Role In The FPL Graph

This working paper is upstream of downstream physical frameworks.  Its main
claim is mathematical: global consistency of local evolution is exactly a
descent condition.  In the set-valued case, the local evolution assignment
must be a sheaf.  In the category-valued case, it must be stack-like.  Specific
physical theories enter only as final specializations of the abstract descent
geometry.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | Dependency |
| --- | --- | --- | --- | --- |
| LGG.1 | Local sectors form a realization site with admissible covers. | Minimal ambient language | `RealizationSite`, `SectorCover` | None / finite cover model |
| LGG.2 | Local evolution laws form a functorial presheaf over the realization site. | Formalizes locality and restriction | `EvolutionPresheaf`, `restrictLaw`, `restrict_id`, `restrict_comp` | LGG.1 |
| LGG.3 | A matching family is a family of local laws whose restrictions agree on overlaps/common refinements. | Defines compatible local data | `MatchingFamily`, `isMatchingFamily` | LGG.2 |
| LGG.4 | A global law maps to a matching family by functorial restriction. | Defines and proves the comparison map is well-defined | `restrictionToMatchingFamily`, `restrictionToMatchingFamily_mem` | LGG.3 |
| LGG.5 | Non-injectivity of the restriction map gives non-unique global continuation. | First failure mode | `not_injective_gives_nonunique_continuation` | LGG.4 |
| LGG.6 | Non-surjectivity of the restriction map gives compatible local data with no global realization. | Second failure mode | `not_surjective_gives_no_global_realization` | LGG.4 |
| LGG.7 | Global consistency over a cover is bijectivity of the restriction-to-matching-family map. | Main definition | `GloballyConsistentOver` | LGG.4 |
| LGG.8 | Global consistency over a cover is equivalent to separatedness plus effective gluing. | Splits uniqueness from existence | `globallyConsistent_iff_separated_and_effectiveGluing` | LGG.5-LGG.7 |
| LGG.9 | Global consistency over all admissible covers is equivalent to the sheaf condition. | Core theorem | `global_consistency_iff_sheaf` | LGG.7-LGG.8 |
| LGG.10 | An overlap-independence witness gives locally admissible data that cannot arise from one global law. | Contradiction witness | `OverlapIndependenceWitness`, `independent_local_laws_fail_on_overlap` | finite two-sector model |
| LGG.11 | If primitive local data are not already a sheaf, consistency requires external patching/sheafification. | No-free-patching theorem | `ExternalPatching`, `no_free_patching` | LGG.5-LGG.9 |
| LGG.12 | If external patching is disallowed, local evolution must already satisfy descent. | Main "only way" result | `descent_forced_by_intrinsic_consistency` | LGG.11 |
| LGG.13 | A sheaf or stack of local evolution laws is geometry in descent form. | Definitional bridge | `DescentGeometry`, `geometry_of_intrinsic_consistency` | LGG.9, LGG.12 |
| LGG.14 | Category-valued local evolution requires descent data, compatible morphisms of descent data, cocycle coherence, and effective descent as an equivalence of categories. | Higher/coherent refinement | `DescentDatum`, `DescentDatumMorphism`, `StackLikeEvolution`, `effectiveDescent_required` | category-valued layer |
| LGG.15 | Any physical law with local evolution and guaranteed global consistency must be ontologically geometric in the descent sense. | Foundational implication | `physical_law_requires_descent_geometry` | LGG.11-LGG.13 |
| LGG.16 | The descent structure that guarantees global consistency is manifest, not merely epistemic representation. | Philosophy-of-physics implication | `descent_structure_manifest_not_merely_epistemic` | LGG.11-LGG.15 |
| LGG.17 | If Schrodinger dynamics is exact and intrinsically globally consistent, its state/evolution structure is ontological or a faithful presentation of a deeper ontology. | Quantum interpretation implication | `schrodinger_exact_implies_manifest_descent_structure` | LGG.16 |
| LGG.18 | Experiments can test whether a proposed exact mathematical structure is doing ontological gluing work; if it is not, the proposed law is not exact. | Experimental interpretation criterion | `exact_law_requires_ontological_gluing_or_deeper_structure` | LGG.16-LGG.17 |
| LGG.19 | Distinguished Reproducing Kernel (DRK) local sectors are a specialization if they are restrictions of realized closed-state/kernel geometry. | Final downstream corollary | `drk_specialization_of_descent_theorem` | existing DRK/FPL closure packages |

## Proof Structure

1. Start with a realization site and a presheaf of local evolution laws.
2. Record functoriality of restriction maps.
3. For every cover, define the set of matching families.
4. Prove that global laws restrict to matching families.
5. Define global consistency as bijectivity of
   `E(U) -> Match(U_i, E)`.
6. Prove the two failure modes: not injective means non-unique continuation;
   not surjective means compatible local data fail to realize globally.
7. Conclude that global consistency over all covers is exactly the sheaf
   condition.
8. Prove the no-free-patching alternative: a non-sheaf presheaf needs an
   external repair mechanism; if external repair is disallowed, the original
   local data must already be a sheaf.
9. Define geometry as a sheaf or stack of structures over the realization site.
10. State the physical-law implication: geometry is ontological, not merely
   epistemic, because the gluing structure is what makes realizations globally
   consistent.
11. State the philosophy-of-physics implication: the mathematical structure
   that supplies descent is manifest, while coordinate/gauge presentations may
   still be representational.
12. State the Schrodinger implication: exact Schrodinger dynamics cannot be
   merely epistemic if it is the intrinsic local-to-global evolution law.
13. State the experimental criterion: a candidate exact law must either make
   its gluing structure ontological or exhibit a deeper ontological gluing
   structure.
14. State the Distinguished Reproducing Kernel (DRK) framework only as a final
   specialization.

## Formalization Guardrails

- Do not make the Distinguished Reproducing Kernel (DRK) framework part of the
  theorem's hypotheses.
- Do not define geometry as metric geometry.  Define it as descent structure
  first; metric, connection, bundle, field, and kernel geometries are examples.
- Keep the first Lean target set-valued and finite-cover.  The manuscript now
  states the category-valued descent category explicitly, but the Lean route
  should still formalize the sheaf version first.
- The "only way" claim is conditional on "without external patching."  If
  patching is allowed, sheafification or another completion operation becomes
  the deeper common structure.
- The contradiction step should use an explicit two-sector nonempty-overlap
  witness, now called an overlap-independence witness.
- The stack section now defines descent-data morphisms and effective descent
  as an equivalence of categories; formalization can still defer this layer.

## Open Formalization Problems

- Choose between a lightweight finite-cover API and mathlib's sheaf
  infrastructure for the first pass.
- Package matching families in a way that can later generalize from equality
  on overlaps to cocycle coherence.
- Formalize external patching conservatively: as a map from primitive presheaf
  data to a sheaf or as a replacement by a sheaf-valued completion.
- Connect the final DRK corollary only after the upstream theorem is stable.
