# What follows from the return datum?

[Single theorem](ReturnCoTower.lean#L47) · [Input](../work-intrinsic-return-coherence/ReturnCoDatum.lean#L35) · [Kernel replay](tower-replay.log)

The only mathematical hypothesis of `co_tower` is `co_datum Q` for a type of labels and a binary relation. This directory adds two theorems and no mathematical definitions. It leaves the earlier development unchanged.

## What enters

The [outer condition](../work-intrinsic-return-coherence/ReturnCoDatum.lean#L35) requires symmetric incidence and a simultaneous line motion, with witnesses for the marks and the displacement. It applies a [process test](../work-intrinsic-return-coherence/ReturnCoTest.lean#L37) to the relation obtained by moving the column. The process requires symmetry, a displacement with a contact condition, eventual gain of a comparison on the reference axis, intersections with that axis, alignment by symmetries, and isolated returns with a common positive comparison for two orders of a product. These conditions hold jointly. Their individual logical independence has not been established.

Expanding the datum reaches 20 project definitions, two structures and their two constructors, plus 13 Lean logical declarations. No theorem, natural number type, Boolean type, field, family classification or kernel formula enters this expansion. The [expanded predicates](../work-intrinsic-return-coherence/coherence-inputs.md) detail the content. Lean logic and type formation are used throughout.

## What comes out

* On the original labels the theorem supplies a unique origin, a distinct reference, two everywhere defined tables, common quadrance and spread readings, and the datum recovered on each face. It records the input through both tables at every finite depth.
* The [agreement proof](ReturnCoTower.lean#L35) identifies both tables after the column motion. A bridge then connects this incidence to a chart where equal rows have equal labels. It carries both original tables entry by entry.
* The [operations transported](../work-intrinsic-row-recovery/IntrinsicRowsCarryBase.lean#L37) include addition, subtraction, multiplication, powers by successor marks, conjunction, disjunction and inverse. The chart provides square roots on its reference line and unique two-sided inverses for nonzero scalars.
* The theorem supplies `Start`, `Partners`, `ReturnsAt`, `OrbitSource`, `IntrinsicChart`, `PointLogic` and `WholeComparison` on that same chart. It proves uniqueness of the uniform unit on its compact table, an axial phase and the formal response at 3/2 at every point. This is a mathematical response condition. Physical calibration would require a further argument.

## Scope

[The earlier existence examples](../work-intrinsic-return-coherence/ReturnCoExamples.lean#L82) witness the full input. They also exhibit failure of a joint completion test and disagreement of two admitted models on whether an interior pair yields the doubled unit on the other face. Uniqueness of the readings for fixed admissible data does not establish a unique complete analytic CH²/CP² geometry.

[PointLogic](../work-native-intrinsic-bits/NativeIntrinsicBitsEntry.lean#L16) supplies verification of proved propositions. Its universal two-valued coverage clause is an equivalence with excluded middle. Recording an implication retains its premise. No theorem here reduces the full input to bare comparison preservation and growth or removes the underlying Lean inference rules.

## Checking

The [checker](CheckTower.lean) collects the transitive dependencies of `co_tower` alone. The [graph](tower-graph.json.gz) gives each declaration, its owner, its kind and all direct dependencies. The graph has 6,953 declarations including 5,385 theorem proofs. Lean 4.29.1 checked those declarations and 66 generated recursors at trust level zero starting with an empty environment. A corrupted proof was rejected. The closure has no Mathlib, concrete field models, four-family search, quotient primitives, proof holes or axiom declarations. It uses Lean equality, inductive types, natural numbers and Booleans.

The preceding [wider audit](../work-intrinsic-return-coherence/README.md) includes examples and other results. Its 7,826 proofs overlap this count. The separate historical ledger retains 4,908 of 7,343 statements. This check adds no historical credits.

Run `python3 -B check_tower.py` to verify the stored inventory. For fresh elaboration and kernel replay in this workspace, using the compiled predecessor modules on the supplied Lean path, run

```sh
ulimit -s 65520
python3 -B check_tower.py --replay
```

The fresh run builds in a temporary directory and compares the complete dependency graph and log against the stored results.
