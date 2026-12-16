# Selection by a joint return and incidence test

[select_direct](ReflectSelection.lean#L63) constructs a closed compact comparison on paired points from a function table satisfying [Test](ReflectSelection.lean#L39). The proof works over an arbitrary type. It never classifies candidate geometries. The direct proof uses neither a scalar field model nor a classification theorem.

The key distinction is **what is required to return**. A table can reproduce every output exactly through inverse maps at every finite step and still miss a run of arbitrarily accurate samples. The new theorem locates that gap. A proof that the primitive datum supplies the missing global condition is still open.

## Exactly what the criterion asks for

Let `K x y z` mean `F x y = z`. Let `P = Links K` be the incidence read from the table. The two conjuncts are tested on the same data. The [input index](Inputs.md) links each project declaration to its Lean source.

1. [LocalReturn F e f o](ReflectCell.lean#L85) requires a probe frame, separation on the unit orbit, a solution of the global path equation, and a successful joint reading at a specified cell. The joint entry for `(e,e)` singles out h. In the recovered arithmetic h is e + e. The cell tested is `(h,e)`. The proof obtains thinness of incidence rows from the stopping condition of that reading. The name refers to the single cell used for calibration. The path equation compares the **whole** table with a saturated reconstruction, and the stop condition still constrains all remaining motions.
2. [Balance P e](ReflectAxis.lean#L82) asks that each admissible run have exactly one tracking row, and that some run track at least one endpoint of each incident axial pair. A [tracking row](../work-intrinsic-marks/MarkLocal.lean#L38) must work at every mark. [AxisRun](ReflectAxis.lean#L40) uses the generator, expression evaluation, speed bound, and a process emitting samples with their projective conjugates. Its inputs are incidence and the unit. The second marker f is absent here. It remains in the frame and return condition.

The [axis proof](ReflectAxis.lean#L47) restricts the emitting process to reachable states and transports the conjugate samples. [change_frame](ReflectSelection.lean#L52) proves that every returning frame on F has the same origin and unit and the same verdict. Existence of an axial contact forces the coverage clause to supply a run. Each run already requires a generator. This explains exactly how [the phase proof](ReflectSelection.lean#L58) obtains it.

[criterion](ReflectSelection.lean#L42) proves equivalence to the earlier marked test on function graphs. The syntactic dependency trace falls from 127 to 117 declarations. This count includes logical primitives and helpers. It measures neither independent axioms nor logical strength. [The previous WLPO theorem](../work-intrinsic-marks/MarkTest.lean) applies via this equivalence. A passing test implies that for every Boolean sequence, either every entry is false or it is impossible that every entry is false.

## What follows

* [local_iff](ReflectCell.lean#L90) proves that the first conjunct alone is equivalent to `ReturnsAt`. The resulting source already supplies the intrinsic chart, including the relational arithmetic, side quadrance, ray and vertex measurements, and point logic for readable propositions.
* With both conjuncts, [select_direct](ReflectSelection.lean#L63) also obtains centre roots, a phase generator and a realization with a full basis on the flag plane. For flags u and v over points x and y, the output flag is the actual pair `(F x y, F y x)`. Closure is proved on this derived carrier. No transfer of closure to the original carrier is assumed.
* [unique_towers](ReflectUnique.lean#L68) relates any two passing tables at any finite depths by a total relation in both directions. It transports incidence and the full ternary comparison, and identifies outputs uniquely on each side. Stable point equality on each side makes the relation single-valued there on every point. This establishes comparison up to correspondence. There is no claim of a unique relabeling or a choice of functions from arbitrary relations.

## What the fixed point test proves

[Stage](ReflectStage.lean) stores a function, its three marks and the return proof. A step forms the flag table. Its definition and the proof that the step can be repeated require no matching hypothesis.

| Result | Exact scope |
| --- | --- |
| [Iteration](ReflectTower.lean#L42) | For every n ≥ 0, stage n + 1 is closed iff the starting table passes Balance. Existence of any closed finite stage, including zero, is also equivalent to Balance. Stage zero alone is treated separately. |
| [Canonical reflection](ReflectFixed.lean#L63) | At stage two an explicit involution preserves each input separately, fixes every output, and preserves both signed comparisons with labels fixed. Exactly one fixed flag lies over each point of stage one. |
| [Inverse maps](ReflectFixed.lean#L93) | Stage one is isomorphic to the **fixed subtype** of stage two by explicit maps with both inverse laws. |
| [Rigidity](ReflectTower.lean#L60) | At depths two and higher, every involution preserving the first argument with the second held fixed is trivial iff point equality on the starting carrier is stable under double negation. Simultaneous symmetries can still move points. |
| [Whole carriers](ReflectIso.lean) | With stable point equality and a representative of the twin operation, every finite stage is isomorphic to stage zero. The maps preserve the three marks, incidence and the operation. |

[The explicit examples](ReflectModels.lean#L47) use the [constructed countable field](../work-field-witness/README.md) closed under square roots of sums of squares and its extension by i. For these two examples the hypotheses for whole-carrier inverse maps are proved. Both reproduce exactly up to isomorphism at all finite depths. Neither is closed at any depth. The extension even has centre roots and periodic axial motion. It has a specific admissible run with no tracking row. The ground field lacks the required phase.

No incidence bridge covers the two examples at any pair of finite depths. [distinct_operations](ReflectEntry.lean#L41) rules out even a total, possibly multivalued correspondence preserving and reflecting all comparison entries. These are counterexamples for the stated flag iteration. They do not address other transformations of the primitive datum, an infinite limit, or uniqueness under the full joint test.

## Existence and proof membership

[exists_selection](ReflectEntry.lean#L50) equates existence of a passing function table with existence of a closed function table having whole comparison. Neither side is proved outright. [ClosedTable](../work-native-intrinsic-limits/NativeFlowDual.lean) includes [Ready](../work-native-intrinsic-limits/NativeFlowReturn.lean), which requires table limits. Analytic identification with CH² and CP², derivation of the whole criterion from primitive invariance, and unconditional existence of the full solution remain open.

[recorded_at](ReflectEntry.lean#L67) shows that the return and closure equivalence can be recorded at every stage. The same proof shows that recording Balance there is equivalent to actual matching. In particular, a proof of the equivalence alone cannot supply a proof of Balance. Kernel-checked membership records a previously established proposition, with its hypotheses intact. Lean's underlying type theory and kernel remain the foundation of the check.

## Verification

This directory is a separate build on the pinned [marks checkpoint](../work-intrinsic-marks/checkpoint.json). The 20 mathematics modules contain 76 named theorems, five generated proof helpers, 14 written definitions and one generated matcher. All 96 declarations are covered. The checker and probes are tooling outside this mathematics inventory.

| Kernel replay | Submitted declarations | Theorems | Additional generated recursors |
| --- | --- | --- | --- |
| Direct selection | 11,209 | 8,147 | 234 |
| Equivalence to the previous criterion | 3,022 | 2,242 | 56 |
| Constructed examples | 12,184 | 8,841 | 242 |
| Combined | 12,458 | 9,070 | 242 |

The combined check then records all 9,070 theorem declarations in two scopes, the constructed incomplete table and conditionally every whole realization. This adds 18,140 membership proofs. The independent [proof reader](proofs/Check.lean) rechecks the direct export and the combined export with memberships in empty Lean 4.29.1 kernel environments at trust level zero. The proof files carry no imports, axioms or quotient primitives. The independent reader reports 11,443 and 30,840 declarations respectively.

The ordinary source import graph includes the [37 historical modules](forbidden.txt) through earlier work. Their declarations are forbidden in all four replay dependency sets. No Mathlib or Drk modules occur on the import path. [Scope.log](probes/Scope.log) shows the difference between the older results using three standard Lean axioms and the new results. Both clean compilations produced identical audit reports.

The [audit](reflection-audit.json), [theorem inventory](theorems.json), [input guide](Inputs.md) and [progress record](foundation-progress.json) describe this checkpoint. To inspect a single theorem or trace a proof dependency, run

```sh
python3 -B probes/query.py ReflectionTest.select_direct
python3 -B probes/query.py ReflectionTest.criterion --to ReflectionTest.prune
python3 -B probes/query.py ReflectionExamples.recorded_models --to FieldModel.no_incidence_bridge
```

To verify the standalone exports, check both clean builds and their pinned predecessors, or rebuild from source, use the respective commands below. The first command needs only the proofs folder, Python and the matching Lean installation. Set `REFLECTION_LEAN_ROOT` if the toolchain is elsewhere.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
