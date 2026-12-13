# Recovering arithmetic before choosing the cubic

This independent Lean build extends [the ray and side constructions](../work-native-ray-spread/README.md). Start at [direct_recovery](NativeOrbitReturnDirect.lean), [OrbitSource](NativeOrbitReturnRebuild.lean) and [OrbitTable](NativeOrbitReturnProjection.lean). The [entry point](NativeOrbitReturnEntry.lean) also includes the results about accepted propositions. Earlier snapshots and the original development are unchanged.

## What the input says

A cell `K x y z` says that the comparison of points x and y has label z. The incidence Q is `Links K`. A link means that in at least one order the pair has an output z whose own row is constant at some label. A row can have more than one label. `SameRow Q x y` means agreement of all incidence tests. Two points are radial if equal or without a common neighbor. Alignment allows a radial representative with the same row.

The theorem [orbit_source_iff](NativeOrbitReturnRebuild.lean) describes all the hypotheses used in direct recovery. There are three candidate marks e, f and o. In this test o is a candidate for an exceptional point. Its isolation has to be proved.

| Input | Precise role |
| --- | --- |
| `Contrast` | A link exists and universal incidence is impossible. |
| `AxisCover` | Every point aligned with e is o or a paired image of e. |
| `RawOrient` | Every point can move to one aligned with e by a simultaneous relation preserving every paired probe. |
| `RawSwap` | Such a relation exchanges e and f. |
| `OrbitSeparated` | Between paired images of e, double negation of equality implies equality. |
| `Thin` | Points with the same incidence row cannot be proved distinct. This is weaker than an equality of points. |
| `PathEquation K e f o (K e e)` | The table agrees cell by cell with its path reading, including closure under substitutions. The stopping test for the second path uses the original unit diagonal. |

The first four conditions form [ProbeFrame](NativeOrbitReturnFrame.lean). Paired changes have two total, onto legs. Each leg preserves alignment with every direction. Together they preserve comparison labels in both argument orders. A probe tests whether the first point is incident with an image of the second under one of these legs. A simultaneous relation is [Coupled](NativeOrbitReturnProbe.lean) when it preserves all such tests and is total and onto. These relations are allowed to have several representatives. For a successful return, [ReturnsAt.coupled_iff](NativeOrbitReturnLift.lean) identifies exactly the simultaneous relations preserving the whole labelled table. This does not identify the table with its symmetry group.

[RawPath](NativeOrbitReturnPath.lean) requires addresses for both arguments, a shifted comparison for them and one for the unit with itself. Two entries run together from the unit under the panel relation. A predicate B tests the final point of the second track. The substitution rule allows points with the same label role or the same readings along both marked pencils. This rule specifies substantial structure beyond preservation under permutations.

## Recovering the marks

1. Under the path equation, each substitution transports the entire table. This permits undoing the substitutions and makes the two pencil readings jointly determine an incidence row. One link supplies a constant row somewhere and hence all addresses. [The probe tests](NativeOrbitReturnLift.lean) then give label transport and the stability required of the exchange.
2. The [propagation argument](NativeOrbitReturnPropagation.lean) reduces constant labels and stillness to two possible orbits. A row is still if every paired image has the same incidence row. Stillness propagates through a link. If paired changes move any row, the exceptional point is the only possible still point. The slide on a productive path rules out contact there.
3. To avoid assuming any motion, [the elimination proof](NativeOrbitReturnEliminate.lean) temporarily supposes a contact at o. In the static case each paired reading reduces to one incidence bit. The slide, exchange and the joint determination of rows decide the contact tests needed at e and o. A constant label would then extend to every row and force universal incidence. The contradiction argument works constructively, without postulating a decision between static and moving actions.
4. Holding one entry of the path at the unit and transporting the other point derives `K o x e` for every x. [ProbeFrame.origin_row](NativeOrbitReturnFrame.lean) needs neither row condition. It works for any B satisfying the path equation. The translation tests use the predicate `Origin` to exclude inactive directions. They supply no witness to an isolated point.
5. With the two row conditions, paired images of e are radial to each other. One obtains the previous trial, a projective chart and the diagonal expansion. [OrbitSource.self_read](NativeOrbitReturnRebuild.lean) proves that any successful B can be replaced by `K e e`. [The half turn](NativeOrbitReturnCentre.lean) now supplies a genuinely moving pair. Isolation, being fixed under every simultaneous transport, and being still under every paired motion each characterize o. The label on its constant row is uniquely e. The proof allows different choices for f.

The original [orbit_reduction](NativeOrbitReturnEliminate.lean) retains the earlier signatures. With the original stopping scan, two distinguishable points and an occupied cell suffice alongside the original orbit, orientation, exchange and reproduction tests. The [singleton calculation](NativeOrbitReturnFlat.lean) shows why simply dropping the distinguishable pair from that statement fails. It addresses that weakened test only.

## Measurements and arithmetic

[DirectMeasurements and DirectOperations](NativeOrbitReturnDirect.lean) come from the diagonal equation. The proof recovers commutativity through the role substitutions and the anchor through a productive path.

* Side quadrance is the diagonal pairing of a displacement. It is independent of the choice of displacement, symmetric, and zero precisely for equal incidence rows.
* A directional spread exists exactly for two nonzero directions. Given diagonal pairings a and b and cross pairings j and l, the overlap t and spread s uniquely satisfy the reading with `t(ab) = jl` and `t + s = e`. Zero spread detects alignment and unit spread detects perpendicularity. The triangle spread law and right triangle quadrance law hold in the recovered affine chart.
* Perpendicular addition realizes addition of represented squared norms. A common scale change realizes their multiplication. Differences of such measurements give precisely the self-adjoint scalars. The signed constructions agree with the addition and multiplication graphs on that domain.
* The same hypotheses give [strip arithmetic](../work-native-homogeneous-shears/NativeHomogeneousArithmetic.lean). It realizes addition, subtraction, multiplication, iteration for generated exponents and the logical operations on bits. The [inverse proof](NativeOrbitReturnInverse.lean) gives a unique two-sided inverse on the live unit axis. A product equalling e is equivalent to the paired inverse test.

These constructions are checked jointly. The directional formula uses the recovered projective sum and product. Constructions from quadrances then reproduce those operations on the stated domain.

## What is fixed

Write F(K) for [OrbitTable K](NativeOrbitReturnProjection.lean). The definition ranges over all source frames for K. It admits the cells generated by the earlier [closure rule](../work-native-role-return/NativeRoleInference.lean) in such a frame. This stage uses the return scan. The projection takes no distinguished point or prescribed exponent as a separate argument.

Given any source, F(K) agrees with the intersection of the returning tables at its incidence and marks. It agrees with the compact cubic, preserves incidence and satisfies the original exact return. F(F(K)) and F(K) agree on every cell. If another source induces the same incidence and uses the same unit, its fixed table must agree with F(K). The second axis and candidate origin may differ. These statements use pointwise logical equivalence.

The [selection results](NativeOrbitReturnSelection.lean) describe the input as a union of powers. There are several equivalent tests for whether the input K agrees with F(K).

* The original reading returns exactly at the given marks.
* A label in the unit diagonal passes the return test and that cell has a unique output.
* At the generated off-diagonal cell (2,1), the cube of 3 is present and the cell has a unique output. [The proof](NativeOrbitReturnDegree.lean) constructs 2 and 3 by successive unit additions.

The last condition is a diagnostic. It does not establish that an unknown input cell has that value. [whole_orbit_table](NativeOrbitReturnProjection.lean) retains existence of a source frame, since a vacuous equality of empty tables cannot establish a solution.

[OrbitSource.conclusions](NativeOrbitReturnResults.lean) returns the recovery statements for both K and F(K). Every full reply to F(K) is again a solution. A proposition on tables transports through this construction when it respects agreement on all cells. [direct_membership](NativeOrbitReturnEntry.lean) preserves the earlier membership test at every point. Reading the report requires an accepted point and its numeral key.

## Open questions

The implication from primitive symmetry alone to the simultaneous input conditions remains open. [orbit_sources](NativeOrbitReturnSelection.lean) relates existence on prescribed incidence and marks to the dual tests. It does not construct an unconditional source. Global selection of the complete complex compact dual, and the identification of an arbitrary input with its projected table, remain open.

For an already realized compact graph, [trial_return](NativeOrbitReturnSample.lean) dispenses with a separate reproduction assumption. Orientation is equivalent to sweep. A [support result](NativeOrbitReturnBound.lean) replaces the unique source condition by double negation of finiteness on the scalar line, under the other support tests. It supplies no numerical bound. See the [remaining obligations](foundation-progress.json).

## Verification

The [theorem inventory](theorems.json) covers 186 named theorems in 35 modules. The [owner report](core-owners.json) checks all 238 declarations, including generated declarations, with empty axiom lists. The audited entry point imports no Mathlib or Drk. The [dependency checks](boundary.json) identify 168 proofs avoiding Nat, 161 of those avoiding the listed continuity and coverage conditions, and 109 proofs avoiding Nat, Int, List and Bool together.

| Replay | Roots | Submitted declarations | Extra kernel recursors |
| --- | ---: | ---: | ---: |
| Raw relational definitions | 13 | 68 | 10 |
| Proofs avoiding Nat | 168 | 5,559 | 93 |
| All proofs | 186 | 10,909 | 230 |

Each [replay](kernel-replay.json) starts with zero imports and trust level zero. The 1,244 declarations reachable from `direct_recovery` exclude both scans, `Cube`, `Dual`, `DualTests`, `Datum`, `ReturnsAt` and `Three`. The proof includes Bool and derives sweep. The broader [comparison with compact measurements](NativeOrbitReturnGeometry.lean) uses an earlier paired scan. The projection uses the table scan. Proof checking still uses Lean's kernel, inductives and inference rules. This audit does not eliminate those rules or establish absolute logical independence.

With the reviewed predecessor snapshots in place, run the checks from this directory.

~~~sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
~~~

