# Projective measurements, arithmetic and a fixed table

This independent extension imports the [reviewed translation development](../work-native-translation/README.md). Its entry point is [NativeTransposeDual.lean](NativeTransposeDual.lean).

For a compact table passing the test, **exactly two complete measurement graphs return that table** up to pointwise agreement. They are compact quadrance and compact spread. Each graph on its own determines both signed tables and the same scalar operations. A shared graph determines a unique fixed table on the given carrier.

The table operator stabilizes after one application, even on arbitrary inputs. Its nonempty fixed points are precisely the tables satisfying the [earlier marked datum](../work-native-polar-transport/NativePolarTransportDatum.lean) for some marks. The operator tests geometric admissibility on a generated cubic table. Those tests and the recipe still need a derivation from primitive reproduction. The empty table is fixed too.

Read [the derivation and limits](transpose.md) for the construction, remaining assumptions and uniqueness statement.

| Question | Proof |
| --- | --- |
| Where do the translation and the contact level come from? | [Zero product and shift](NativeTransposePivot.lean), [column recovery](NativeTransposeProject.lean), [pivot calibration](NativeTransposeAnchor.lean) |
| How does a relational symmetry force commutation? | [Three cubes](NativeTransposeCubes.lean), [adjoint](NativeTransposeStrip.lean), [order of factors](NativeTransposeOrder.lean), [both signs](NativeTransposeExtend.lean) |
| Which geometric moves still enter the test? | [Pairs of reversals](NativeTransposeMotions.lean), [unordered contact and full test](NativeTransposeLabel.lean) |
| How do we recover arithmetic from a measurement? | [Frame and decoder](NativeTransposeRead.lean), [live readings](NativeTransposeFixed.lean), [arithmetic](NativeTransposeArithmetic.lean), [two choices](NativeTransposeChoices.lean) |
| How is the original table tested without assuming its recovery? | [Projection](NativeTransposeProjection.lean), [folding](NativeTransposeFold.lean), [idempotence](NativeTransposeRepeat.lean), [uniqueness](NativeTransposeCommon.lean) |
| What enters the supported solution? | [State](NativeTransposeState.lean), [report](NativeTransposeReport.lean), [membership](NativeTransposeSolution.lean), [closure](NativeTransposeDual.lean) |

## Verification

[All 172 theorem statements](theorems.json) and [the scope record](foundation-progress.json) cover this extension. The 31 mathematical modules own 319 declarations, including 236 theorem declarations after elaboration. All have empty Lean axiom lists. The [dependency check](check_boundary.py) covers every public proof, the input definitions and required paths through the recovered results.

The [empty-environment replay](kernel-replay.json) of all public proofs submits 8,198 declarations and generates 184 additional recursors. The geometric subset of 161 avoids Nat, Int, List, Cover and Settled. Fifty proofs also avoid Bool. All 37 selected input definitions avoid those four data types. The supported solution uses natural indices. The import audit excludes Mathlib and Drk. These checks depend on the Lean kernel and its inference rules.

Run from this directory on the recorded host with Lean 4.29.1.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command compiles all new mathematical modules in a fresh directory against pinned upstream artifacts, then regenerates and compares the declaration inventory and seven replay inventories. The receipts use absolute paths.
