# Lean Map: Local Evolution And Global Consistency

Canonical Lean modules for this paper should eventually live under:

- `Drk.Papers.LocalGlobalGeometry`
- `Drk.Papers.LocalGlobalGeometry.Basic`
- `Drk.Papers.LocalGlobalGeometry.Matching`
- `Drk.Papers.LocalGlobalGeometry.SheafCondition`
- `Drk.Papers.LocalGlobalGeometry.NoPatching`
- `Drk.Papers.LocalGlobalGeometry.DescentGeometry`
- `Drk.Papers.LocalGlobalGeometry.DRKSpecialization`

The upstream theorem should be formalized before the Distinguished Reproducing
Kernel (DRK) specialization.  The first pass should use a finite cover model
unless mathlib sheaves can be introduced without dragging the proof structure
into category-theory overhead.

## Prospective Objects

- `RealizationSite`: sector type plus restriction/overlap data.
- `SectorCover`: finite indexed cover of a sector.
- `EvolutionPresheaf`: local law carrier with restriction maps.
- `MatchingFamily`: compatible local laws on a cover.
- `restrictionToMatchingFamily`: map from global laws to matching families.
- `GloballyConsistentOver`: bijectivity of the restriction map for one cover.
- `GloballyConsistent`: global consistency over all admissible covers.
- `SeparatedOver`: injectivity of the restriction map.
- `EffectivelyGluingOver`: surjectivity of the restriction map.
- `OverlapIndependenceWitness`: two local sections with unequal overlap
  restrictions.
- `PrimitiveLocalPresentation`: presheaf before any global gluing test.
- `ExternalPatching`: replacement/filter/quotient/completion into descent
  data.
- `DescentGeometry`: sheaf/stack-like structure of local realizations.
- `DescentDatum`: category-valued local objects plus overlap isomorphisms,
  normalization, and cocycle coherence.
- `DescentDatumMorphism`: local morphisms compatible with overlap
  isomorphisms.
- `EffectiveCategoryDescent`: equivalence between global objects and descent
  data.

## Prospective Theorems

- `not_injective_gives_nonunique_continuation`
- `not_surjective_gives_no_global_realization`
- `globallyConsistent_iff_separated_and_effectiveGluing`
- `global_consistency_iff_sheaf_condition`
- `independent_local_laws_fail_on_overlap`
- `no_free_patching`
- `descent_forced_by_intrinsic_consistency`
- `geometry_of_descent`
- `descentDatum_category`
- `stack_descent_target`
- `drk_specialization_of_descent_theorem`

## Near-Term Formalization Path

1. Implement a finite two-sector overlap model.
2. Define functorial restriction maps.
3. Define matching families and the global-to-local restriction map.
4. Prove the restriction map lands in matching families.
5. Prove the injective/surjective failure lemmas.
6. Package global consistency as bijectivity.
7. Prove the finite-cover sheaf-condition theorem.
8. Add overlap-independence witnesses.
9. Add the no-free-patching alternative.
10. Define descent-form geometry.
11. Only then add the final DRK specialization module.

## Final DRK Imports

The specialization module should import existing Distinguished Reproducing
Kernel (DRK) / FPL structure rather than reprove it:

- `Drk.Papers.Common`
- `Drk.Papers.Common.Reproduction`
- `Drk.Papers.NoFreeParameters`
- `Drk.Papers.NoFreeParameters.Overlap`
- `Drk.Papers.NoFreeParameters.Ladder`

Likely existing objects:

- `ExactClosedState`
- `ExactFixedPoint`
- `NonProjectiveExact`
- `SelectionFromLadderData`
- normalized overlap packages
- canonical CH2 normalization/global kernel witnesses
