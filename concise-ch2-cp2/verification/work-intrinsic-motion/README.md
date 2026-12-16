# Reconstructing the paired symmetries of the table

[select_motion](MotionSelection.lean#L74) starts with an arbitrary binary operation F and three marks e, f, o. It assumes [LocalReturn](../work-intrinsic-reflection/ReflectCell.lean#L85) and [Reproduces](MotionLaw.lean#L49). Together they suffice to construct a full closed compact comparison on paired points, including a basis and realization. The original table has the intrinsic chart, side quadrance, spread readings, arithmetic, point logic, height comparison and centre roots. No list of geometries enters this proof.

**The main result is an equivalence.** Given the returning table, [reproduction of paired motions](MotionLaw.lean#L76) is equivalent to the earlier [Balance](../work-intrinsic-reflection/ReflectAxis.lean#L82) test. The statement of the new condition uses finite tests on comparisons and the resulting motion relations. The hypotheses have genuine mathematical content. [The explicit obstruction](MotionWitness.lean#L28) shows why the earlier finite reproduction result leaves a gap.

## What is preserved

Write K(x,y,z) for F(x,y) = z and P for Links K. A [linked pair](../work-native-total-comparison/NativeTotalPairs.lean) consists of two relations M and N. Both cover inputs and outputs and preserve alignment with every direction. Whenever M takes x to u and N takes y to v, they preserve every label z in both orders.

    K(x,y,z) ↔ K(u,v,z)        K(y,x,z) ↔ K(v,u,z)

These are paired actions. The two arguments can move differently. The labels themselves stay fixed. K is distinguished from its symmetry relations throughout. The first hypothesis LocalReturn still contains a probe frame, separation and a global path equation along with the calibration of one off-diagonal entry. It requires more than mere population of the table.

## From finite samples to motion relations

1. A [trace](MotionTrace.lean#L42) gives samples at the geometrically defined marks. It requires expression evaluation, a speed bound and a process emitting points together with their projective conjugates. Its phase i is recognized by incidence with its conjugate. [generator_edge](MotionPhase.lean) proves the equivalence to the old generator formula. Existence of a trace still carries phase information.
2. For a trace U and radial offset c, a [passing pair](MotionChart.lean#L43) through mark k sends e on the first side to a point a with a = c + z in projective addition. At every mark through k the sample must be within two allowed incidence balls of z. [prefix_pass](MotionChart.lean#L75) gives such a pair at offset o or e for every k. The choice can depend on k.
3. A left assignment x ↦ u survives in the chart c when every prefix admits *some* passing pair whose first side contains this assignment. The [right relation](MotionChart.lean#L53) is constructed independently from second sides. The witnesses may vary with the prefix, assignment and side. A chart returns when the two resulting relations are themselves a linked pair.
4. [Regular](MotionCharts.lean#L41) requires that for any two distinct radial offsets, one chart or the other returns. This is a positive disjunction. The test takes no meeting point as input.

The proof of [persistence](MotionPersist.lean) uses one surviving assignment with nonzero input to determine the unit image across all prefixes. The left side uses [uniqueness of the scale](MotionPin.lean#L65). The right side uses the incident partner of e to recover the left scale. Once the meeting point is unique, [recombination](MotionRecombine.lean) proves preservation of every table label even for assignments obtained separately.

[regular_iff](MotionCharts.lean#L89) proves that regularity is equivalent to existence of a unique meeting point z. The converse uniqueness argument uses the two phase endpoints, the origin and the unit to find two distinct offsets which work simultaneously for two proposed values. These four points are derived inside the geometry. There is no classification of candidate spaces.

## One exceptional chart and the fixed origin

For a regular trace there is [exactly one failing radial chart](MotionRead.lean#L64). Its offset c recovers the meeting point by c + z = o. No assignment with nonzero input survives there on either side. For every returning chart the surviving relations are [maximal](MotionMaximal.lean#L52) among linked pairs, and [one common nonzero left assignment](MotionMaximal.lean#L59) determines both relations pointwise.

[The atlas theorem](MotionMaximal.lean#L73) proves that **one regular trace contains every linked pair at a unique offset**. Given a motion with unit image a, the appropriate offset solves c + z = a. The carrier already supplies the possible offsets. Free movement of c therefore does not by itself show that the motions can be generated at the fixed origin o.

The other part of Reproduces is [Rebase](MotionLaw.lean#L42) for one trace. For each returning chart its two relations must be included in the surviving relations of a trace at offset o. The new trace can depend on the chart. The allowed alternatives are direct inclusion or exchange of the sides after composing with a linked pair taking e to its incident axial partner. This rule tests whole relations. [rebase_iff](MotionLaw.lean#L53) shows that on a regular trace it is equivalent to generating every original linked pair in this way. [full_range](MotionLaw.lean#L70) propagates it to every trace.

## What remains to derive

[remaining](MotionUnit.lean#L86) gives the exact four conditions below under ReturnsAt. Every one must hold on the same table.

| Requirement | Meaning |
| --- | --- |
| Centre roots | Each central involution has a central square root in the existing relational sense. |
| [Germ invariance](MotionGerm.lean) | Paired motions preserve membership in all positive balls about the origin. This controls uniqueness. |
| [Visibility invariance](MotionOrbit.lean) | The axial points seen by a trace through a tracking row or its tagged partner stay visible under the paired motions. This controls coverage. |
| Persistence | For every trace there is an offset where at least one assignment on either side with nonzero input survives all prefixes. This supplies existence of a meeting point. |

The first two together are equivalent to [one regular trace](MotionUnit.lean#L58). Centre roots together with visibility invariance are equivalent to [reproduction at the fixed origin](MotionUnit.lean#L72) for the full range of motions. [The example](MotionWitness.lean) uses the earlier countable field extended by i. It has centre roots, periodic axial motion and germ invariance. It generates every motion through a single regular trace at variable offsets. That trace cannot rebase. A second trace passes every finite prefix and has no surviving nonzero assignment at any offset. Both remaining failures occur on this one table. Their logical independence is open.

[MotionEntry](MotionEntry.lean) proves that the new condition propagates through every finite flag iteration. Membership of this *equivalence* holds at every stage. Recording the reproduction proposition itself is equivalent to closure at the next stage. [motion_wlpo](MotionSelection.lean#L46) gives the necessary logical consequence for Boolean streams. For every Boolean sequence the solution implies the disjunction that all entries are false or that this is impossible. This is WLPO.

Unconditional existence of a full solution, derivation from the primitive datum alone, and identification with analytic CH² and CP² remain open. No derivation of Lean's underlying inference rules is claimed.

## Standalone input and proof audit

[Datum.lean](proofs/Datum.lean) is the complete joint input with only Lean's implicit Init import. Its last definition is `MotionTest.Test`. The [input guide](Inputs.md) links the names to their original source locations. The input uses 123 declarations including 14 core logical ones. The previous test used 117. The new formula has a larger vocabulary and exposes the motion law directly. The two versions are provably equivalent. Neither the earlier matching predicate nor its generator, row tracking or intersection predicates occur in the new test.

The 21 mathematics modules have 66 named theorems and 16 definitions. Eleven of the new definitions occur in the input. The five auxiliary definitions are Seen, Invariant, GermInvariant, Compatible and RangeLaw. No mathematical declaration is excluded. The reader, replay program and inspection probes are separate verification tools.

| Replay | Submitted declarations | Theorems | Generated recursors |
| --- | --- | --- | --- |
| Direct construction | 11,270 | 8,192 | 234 |
| Equivalence with Balance | 3,021 | 2,253 | 56 |
| Explicit obstruction | 12,141 | 8,799 | 242 |
| Combined proof | 12,463 | 9,058 | 243 |

Each replay starts with an empty Lean 4.29.1 kernel environment at trust level zero. After the combined proof passes, the checker records all 9,058 theorems in the constructed incomplete table and again conditionally in every whole realization. The two scopes add 18,116 membership terms. The combined standalone proof therefore contains 30,822 declarations including 27,174 proofs. These counts include transitive dependencies and are specific to this checkpoint.

The [standalone reader](proofs/Check.lean) follows the input dependency graph in each binary export. It checks all 109 project declarations against freshly compiled Datum, including types, definition bodies, constructors and the expression recursor. It then replays the proof file with no imports, axioms or quotient primitives. The source project transitively imports [37 earlier modules](forbidden.txt) from the family search, whose declarations are disallowed in **every** proof replay. There are no Mathlib or Drk module imports. Neither the direct proof nor the equivalence proof uses the concrete field examples. See the [historical controls](probes/Scope.log), [theorems](theorems.json), [audit](motion-audit.json) and [progress record](foundation-progress.json).

This is a separate build pinned to [the reflection checkpoint](../work-intrinsic-reflection/checkpoint.json). To independently verify the two exports and standalone input, run the first command below. It requires only Python, the proofs folder and a matching Lean installation. Set `MOTION_LEAN_ROOT` to its directory if necessary. The second command checks the two archived builds and all pinned inputs. The third additionally rebuilds.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

To inspect a statement or trace a dependency, run

```sh
python3 -B probes/query.py MotionTest.select_motion
python3 -B probes/query.py MotionTest.reproduction_iff --to MotionTest.pin_right
python3 -B probes/query.py MotionModels.recorded_obstruction --to Escape.missed_pair
```
