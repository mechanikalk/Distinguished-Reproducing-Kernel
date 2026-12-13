# From incidence to quadrance, spread and arithmetic

This independent extension imports [the sealed cell-probe development](../work-native-cell-probes/README.md). The entry point is [NativeTranslationDual.lean](NativeTranslationDual.lean). Read [the construction and its limits](translation.md) for the order of the deductions.

**Main result.** On a point carrier satisfying the marked motion test, either complete compact measurement graph reconstructs the incidence relation, identifies the unit, and recovers the seven arithmetic and logical relations by point movements. The measurements themselves are derived. The projective motion hypotheses remain open at the level of primitive reproduction.

| Question | Lean result |
| --- | --- |
| How much movement is needed? | [PivotMove.slide](NativeTranslationOnto.lean) proves reversibility after identifying output rows with identical incidence. |
| How are scalars and the pairing defined? | [shift_add, centre_mul, read_pair](NativeTranslationDraw.lean) check the point constructions. |
| Where do the two measurements come from? | [read_gram](NativeTranslationMeasure.lean) and [motion_values](NativeTranslationGeometry.lean) prove the two sign conventions, compact existence and uniqueness, and the second domain. |
| How can one graph suffice? | [redraw_arithmetic](NativeTranslationDecode.lean) and [motion_inverse](NativeTranslationOps.lean) recover the operations and prove unique two-sided inversion on the nonzero axis. |
| What is preserved by a symmetry? | [table_motion](NativeTranslationLaws.lean) distinguishes exact label preservation from transport along a pencil. |
| Which requirements are recovered? | [motion_bootstrap, motion_table, motion_fixed](NativeTranslationState.lean) and [table_datum](NativeTranslationCycle.lean) connect the tests to the earlier marked datum. |
| How do the proofs enter the solution? | [TranslationReport](NativeTranslationReport.lean) and [supported_translation](NativeTranslationSolution.lean) carry the implications at every supported level. |

## Reproducibility

The [proposition index](theorems.json) lists all 211 explicit theorems with their statements and axiom inventories. The [scope record](foundation-progress.json) lists starting hypotheses, conclusions and open obligations. [The dependency check](check_boundary.py) verifies positive proof links and exclusions. Its [output](boundary.json) separates the motion input, the raw arithmetic and measurement graphs, the alternative table tests and the supported solution.

All 421 declarations owned by the 39 mathematical modules have empty Lean axiom lists, including 292 theorem declarations after elaboration. The public proofs replay at trust level zero from an empty kernel environment with 7,932 submitted declarations and 179 additional recursors. Of these 211 proofs, 200 avoid Nat, Int, List, Cover and Settled, and 146 also avoid Bool. All 35 audited starting definitions avoid those four data types. The support layer still uses natural indices. The native import inventory excludes Mathlib and Drk.

Run these checks from this folder on the recorded host with its Lean 4.29.1 installation.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The rebuild compiles the 39 new sources into a fresh directory using pinned upstream artifacts. It regenerates and compares the declaration inventory and seven kernel replay inventories. The evidence uses absolute paths. The audit covers this extension and its proof dependencies. It makes no blanket claim about the other projects in the checkout.
