# Projective area and arithmetic

This directory extends the separate [continuity development](../work-native-projective-continuity/README.md). The mathematical entry point is [NativeAreaDual.lean](NativeAreaDual.lean). The original development and the preceding checkpoints are unchanged.

## Start here

* [The geometry](projective-area.md) follows two areas through the construction and lists the hypotheses at each stage.
* [bootstrap_areas](NativeAreaBootstrap.lean) starts from a marked incidence plane satisfying `Generation.Planar`. It constructs both compact readings and proves that either one supplies the arithmetic and both signed tables. There is no input kernel or measurement table in this theorem.
* [survey_iff](NativeAreaSurvey.lean) answers a different question. For a candidate table, totality, a reflection constraint on its labels and regular area observations suffice to recover the full signed kernel. The argument needs a reciprocal panel and absence of self-incidence at its unit.
* [symmetry_limit](NativeAreaReturn.lean) gives the obstruction to relying on transformations alone. For any realized table, its transpose has the same edges, actions and selected motions. Its regenerated table agrees with the original, and at least one transposed entry differs.
* [generated_by_area and RealizedTable.solution](NativeAreaDual.lean) compare generation from incidence with the accepted levels of the stored solution. The two directions are implications. Neither asserts that the primitive datum has a model or selects one up to isomorphism.

## Checks

The [theorem index](theorems.json) contains 172 named statements in 38 new mathematical modules. [Ownership](core-owners.json) covers all 274 declarations including generated projections and auxiliary declarations. All have empty Lean axiom lists. There are no Mathlib or Drk imports in the audited closure. Closure counts describe this extension and its dependencies, not every file in the parent repository.

The [boundary audit](boundary.json) records 160 direct proofs without Lean natural numbers, integer arithmetic, a supplied chart model or the numbered solution. Of these, 158 also avoid the coverage and selected limit predicates. The remaining 12 named proofs attach the results to the inherited solution and compare its criteria. The [seven kernel checks](kernel-replay.json) each start with no declarations, no imports and trust level zero. The largest submits 5,419 dependencies of all named proofs and generates 134 further recursors. This checks elaborated proof terms. It still uses Lean's type theory and kernel.

Run from this directory with the recorded Lean installation and the pinned predecessor artifacts.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command recompiles this extension in a fresh directory and compares both new inventories. Earlier modules are hash-checked and reused. The [scope record](foundation-progress.json) lists the remaining inputs. The reviews cover [geometry](reviews/geometry-review.json), [symmetry](reviews/symmetry-review.json), and [integration](reviews/integration-review.json).
