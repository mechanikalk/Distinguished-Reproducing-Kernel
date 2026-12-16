# Two truth values in the recovered chart

[The main theorem](NativeIntrinsicBitsEntry.lean#L47) constructs geometric measurements, scalar operations, two truth values and logical operations together. Each operation is a relation on points. Neither a natural number type nor a Boolean type occurs in the dependencies of any of the 41 new proofs.

## What has to hold

The ternary relation `K x y z` records a comparison of x and y with output z. The incidence relation `Links K` is read from its cells. The [previous snapshot](../work-native-orbit-return/README.md) defines the tests on three candidate marks e, f and o.

* `ProbeFrame` requires contrast, coverage of the unit axis by paired motion with the exception of o, orientation toward the axis and an exchange of e and f. The last two tests use simultaneous changes preserving all paired probes.
* `OrbitSeparated` permits eliminating double negation of equality for two paired images of e. `Thin` rules out demonstrably distinct points with identical incidence rows.
* `PathEquation K e f o (K e e)` requires agreement on every cell with the two coupled paths closed under role substitutions. The second path reads the unit diagonal.

These conditions hold together exactly when [OrbitSource](../work-native-orbit-return/NativeOrbitReturnRebuild.lean) holds. How much primitive symmetry alone forces remains open. No input supplies a field, quadrance, spread, reciprocal, arithmetic table or truth table.

## The construction

The [isolated row](../work-native-orbit-return/NativeOrbitReturnFrame.lean) gives the origin o and the comparisons `K o x e`. The [slide at the negative unit](NativeIntrinsicBitsContact.lean) gives the anchor. The role of the unit then forces commutativity. This replaces the use of a Boolean sign argument in `Projective.form`. The arithmetic still uses sign identities. A [diagonal calculation](NativeIntrinsicBitsMarks.lean) shows that the only label at the origin paired with itself is e. Every admissible frame for this K has the same origin and unit. No uniqueness for the second axis is claimed.

[The chart](NativeIntrinsicBitsChart.lean) gives side quadrance and spread of nonzero directions, their triangle identity and the right triangle law. Zero side quadrance detects agreement of incidence rows. Zero spread detects alignment and unit spread detects perpendicularity. [Strip constructions](../work-native-homogeneous-shears/NativeHomogeneousArithmetic.lean) give addition, subtraction, multiplication and powers at generated exponent marks. Every nonzero point of the scalar axis has a unique two-sided inverse characterized by paired motion. Signed constructions from differences of quadrances reproduce addition and multiplication on the self-adjoint scalars. These results concern the recovered affine chart.

The strip product singles out just two points by the equation `x × x = x`. They coincide with the origin and the unit read from K. With these points written as 0 and 1 the operations have the following descriptions.

| Operation | Construction on the two points |
| --- | --- |
| x AND y | x × y |
| x OR y | (x + y) − (x × y) |
| NOT x | 1 − x |
| x implies y | (NOT x) OR y |

[All eight binary entries](NativeIntrinsicBitsTruth.lean) have unique outputs. [The algebra proof](NativeIntrinsicBitsAlgebra.lean) gives closure, involution, complements, both De Morgan laws and both distributive laws. The [table definitions](NativeIntrinsicBitsRead.lean) range over every source frame. Their outputs on represented inputs agree even when different frames supply the steps.

## Which propositions have readings?

`ReadsBit K P x` means that x is one of the two points and P is equivalent to x being the unit. `VerifiedBit K P` requires a reading at the unit. [The logical results](NativeIntrinsicBitsLogic.lean) hold given a source.

* A verified reading of P exists exactly when P holds. In one direction a proof of P produces the reading. In the other direction the reading supplies a proof of P.
* Some reading of P exists exactly when P or its negation holds. Giving every Lean proposition a reading is equivalent to excluded middle. The proof assumes no decision procedure.
* For represented propositions, logical equivalence is equality of their points. Negation, conjunction, disjunction and implication have the expected meanings. When the premise and implication both read one, the conclusion reads one.

[Readback](NativeIntrinsicBitsEntry.lean#L52) records the source condition, the chart, the verification equivalence and the modus ponens rule as verified propositions. The proof uses the source witness. Applying readback to that witness preserves its dependencies. Deriving the source conditions independently remains a [separate obligation](foundation-progress.json). The earlier [fixed table](../work-native-orbit-return/NativeOrbitReturnProjection.lean) is unique for given incidence and unit among fixed sources. Identifying the input with that table also remains open.

## Verification

The [inventory](theorems.json) records 41 theorems in ten modules. [All 62 declarations](core-owners.json) have empty axiom lists. The compiled import inventory excludes Mathlib and Drk. The [proof dependency check](boundary.json) excludes `Bool`, `Nat`, `Int`, `List`, both scans, `Projective.form`, `Cube`, `Dual`, `DualTests`, `Datum`, `ReturnsAt` and `Three` for every new theorem. This concerns reachable proof terms. Earlier imported modules contain other results with broader dependencies.

| Empty kernel replay | Roots | Submitted declarations | Additional recursors |
| --- | ---: | ---: | ---: |
| Source, strip and truth definitions | 18 | 92 | 13 |
| intrinsic_recovery | 1 | 1,253 | 29 |
| All proofs | 41 | 1,257 | 29 |

Each [replay](kernel-replay.json) starts with no imports and trust level zero. The proofs use Lean's propositions, inductive types, equality and inference rules. Checking that the declarations use no axioms leaves those rules in place.

From this directory with the pinned predecessor builds available, run the following commands. The final command recompiles the ten new modules in isolation and regenerates both audits.

~~~sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
~~~
