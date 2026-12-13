# Which symmetry identifies the unit?

This appendix to [the projective arithmetic proof](../work-native-relational-frame/relational-frame.md) distinguishes three actions on a state.

* An incidence `Bridge` covers both sides of a binary relation and preserves its truth in both directions. It can be a correspondence.
* `Reindexes K D` applies one correspondence to all three arguments of the ternary table, including its output.
* The earlier paired `Action` uses separate motions of the two inputs and keeps each output label unchanged.

## The origin and the unit

[still_iff](NativeUnitSelectionOrigin.lean) proves that the origin is the only point fixed under **all** incidence bridges once the incidence spine has been recovered. By homogeneity a fixed point must already lie on the unit axis. The exchange also fixes that point, so it is silent to both pencils. It is therefore the origin. Conversely every bridge preserves origins.

[no_invariant_unit](NativeUnitSelectionOrigin.lean) exhibits a second point satisfying any bridge-invariant predicate that holds at the unit. An axis exchange takes the unit to the distinct transverse point. This rules out a unique selector respecting every incidence correspondence. It does not imply that the exchanged point is another admissible unit. That conclusion would require invariance of admissibility itself.

## What a constant row adds

[fixes_compatible](NativeUnitSelectionResidue.lean) and [visible_unit](NativeUnitSelectionArithmetic.lean) apply to any compatible partial table. The value of a constant row identifies the same unit in every completion. A bridge preserves the least incidence-preserving subtable under simultaneous relabelling exactly when it fixes that unit. Some incidence bridge therefore fails to preserve this subtable. Preserving the full ternary table also forces the unit to be fixed.

[row_bootstrap](NativeUnitSelectionArithmetic.lean) takes the value of that row and either complete compact projective measurement graph. It recovers the unique full table, both measurements, and all seven scalar operation graphs on the restored table and its residue. See the [scope of the operations](../work-native-relational-frame/relational-frame.md) for the exponent and bit domains.

This is a conditional result. The compatible table supplies a row, and the earlier incidence and response constraints are still required. A proof that primitive relational reproduction selects these conditions or forces the full complex realization remains open. The three modules are a separately checked appendix to the earlier supported solution.

## Verification

The [nine theorem statements](theorems.json) and [dependency checks](boundary.json) describe the extension. All 15 owned declarations, including a generated match definition, have empty axiom lists. The [kernel replay](kernel-replay.json) includes all nine proofs, with 2,311 submitted declarations and 50 additional kernel recursors. All nine proof paths avoid Lean natural numbers. The proof of the unique fixed point of incidence uses neither a response table nor the prior datum. The audit found no Mathlib or Drk imports.

From this directory on the recorded Lean 4.29.1 host, recheck the pinned files or recompile all three modules against the earlier verified copy.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
