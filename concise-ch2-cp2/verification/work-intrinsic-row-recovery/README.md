# Recovering the geometry from entire rows

[Closed example](IntrinsicRowsEntry.lean#L71) · [Core criterion](IntrinsicRowsBase.lean#L41) · [Expanded definitions](rows-basis.md) · [Theorem index](rows-inventory.md)

The previous development required `Thin Q`. If two names had exactly the same incidences, assuming that they were unequal had to lead to a contradiction. This condition has been removed from the input. Lean constructs a point for each distinct incidence row and proves that it works as an exact point of the chart. Comparisons, the unit, the two measurements and both symmetry tests also work directly on the original names.

The scope of the change is explicit in [ir_old](IntrinsicRowsBase.lean#L47) and [ir_table_iff](IntrinsicRowsTable.lean#L54). Adding thinness to the new law recovers the earlier law in both formulations. On a space with duplicate names the exact chart belongs to the space of rows. The [example](IntrinsicRowsEntry.lean#L71) satisfies the new law but admits no table satisfying the old law on those names.

## Which conditions remain?

For a binary relation Q the marks e and o are existentially quantified. The [ambient conditions](IntrinsicRowsBase.lean#L36) require symmetric incidence, an isolated origin, a parallel displacement through the marks, turns carrying each point to a row aligned with the reference and a decision between contact with the reference axis and silence there. The last decision supplies either an actual contact or a proof that all contacts fail. The [common return](rows-basis.md#sc_cycle) requires one positive length to work both for returning the direction and for reaching every radial target across the paired motions. These are simultaneous restrictions. Mere preservation of a binary relation has not been shown to imply them.

* [Exact axis names](IntrinsicRowsBase.lean#L82) follow from the joint conditions. The argument permits duplicate names away from the reference axis. Arbitrarily duplicating the reference itself need not preserve the conditions.
* [Two readings](IntrinsicRowsNames.lean#L40) suffice. Read a point on the reference axis, turn the point and read it again. The same turn works for every point. Two resulting pairs are equal exactly when every incidence of their inputs agrees.
* The [point space](IntrinsicRowsSpace.lean#L36) consists of occupied pairs. The evidence of occupancy is a proposition. No representative is chosen. [ir_construct](IntrinsicRowsSolve.lean#L37) proves the return on this space and [ir_solve](IntrinsicRowsSolve.lean#L55) obtains the old Start chart and repeat law.
* [ir_match](IntrinsicRowsUnique.lean#L41) identifies any two separated realizations of the same names by a unique incidence correspondence respecting those names. This is uniqueness of a presentation relative to a given input. The theorem does not compare arbitrary input relations. [ir_invariants](IntrinsicRowsUnique.lean#L74) includes the agreement of arithmetic and both signed geometries under that correspondence.

## Where the two adjoint signs occur

[ir_rotate](IntrinsicRowsOperators.lean#L62) gives the following identities on every separated realization. Here P is the positive form for the compact CP² model and N is the indefinite form for the hyperbolic CH² model. The identities are on the recovered scalar codes for the three homogeneous coordinates.

| Operator | P | N |
|---|---|---|
| Hyperbolic boost B | Self-adjoint | Skew-adjoint |
| Compact generator C | Skew-adjoint | Self-adjoint |
| Common scalar rotation | Skew-adjoint | Skew-adjoint |

One phase couples the operators in every direction, giving `C(i v) x = i (B(v) x)` in the code equality. [ir_adjoints](IntrinsicRowsOperators.lean#L41) also proves the converse criterion on a given Start chart of the rows. It combines the distinguished axis on names, the two signed operator tests, their product trace and the response constraint at every point. The four signs alone do not supply the joint condition.

## What can be read on the original names?

* The [cubic comparison](IntrinsicRowsRead.lean#L49) has one literal value for every pair of names. Its links recover Q. Its [constant row](IntrinsicRowsMark.lean#L34) fixes the unit and [rebuilding the table](IntrinsicRowsMeasure.lean#L74) gives exactly the same entries. [Unit uniqueness](IntrinsicRowsTable.lean#L77) compares two marks giving the same table. It leaves open different tables on the same graph.
* [Quadrance and spread](IntrinsicRowsMeasure.lean#L59) read directly from the compact table agree with the projective constructions. Both signed [measurement relations](IntrinsicRowsCarry.lean#L147) and [arithmetic](IntrinsicRowsCarryBase.lean#L192) survive passage to the rows, including addition, subtraction, multiplication, exponentiation, conjunction, disjunction and inverse.
* [ir_actions](IntrinsicRowsActions.lean#L47) recovers the simultaneous and paired symmetries exactly. [ir_relation](IntrinsicRowsTable.lean#L68) recovers the criterion on Q from existence of a matching table and conversely.

## Growth, fixed states and recording proofs

Three different questions about uniqueness arise here.

1. The occupied rows are unique up to the correspondence respecting the given names.
2. A table can reproduce itself exactly. Rebuilding it again preserves each entry. This does not imply that every reproducing table is the same.
3. A nonempty set S can be fixed by adjoining all outputs from pairs in S and then closing downwards in the radial order. [ir_unique_map](IntrinsicRowsGrowth.lean#L97) proves that uniqueness of these fixed sets is invariant on passage to the rows. [ir_generated](IntrinsicRowsExpand.lean#L60) identifies the precise remaining condition. Every point must lie in the radial closure of some finite stage. Equivalently, on the recovered chart every square value must be bounded above by a natural mark, as proved in [ir_bound](IntrinsicRowsExpand.lean#L68).

[Strict growth](IntrinsicRowsExpand.lean#L37) follows without assuming this bound. Start with the isolated names. At every step all earlier comparisons are preserved and some previously present point has a diagonal comparison whose value lies outside the entire previous radial closure. The [closed example](IntrinsicRowsEntry.lean#L71) realizes both strict growth and radial uniqueness at once. It uses the earlier countable complex model and adds a duplicate transverse name. No hypothesis is supplied to this example.

[ir_write](IntrinsicRowsRecord.lean#L46) needs just an isolated origin, a constant row there and a value on every diagonal to record any proved proposition at every finite depth. [ir_record](IntrinsicRowsExpand.lean#L79) recovers the table condition from the records of the ambient relations, common return and table agreement. It includes the finite recording rule itself. Writing a record requires a proof of the recorded proposition. A record of an implication retains its hypotheses.

The general result leaves the natural mark bound open. It also leaves open uniqueness of the whole geometry from preservation and expansion alone, completeness of the usual complex field, and a physical unit of length. Lean's type formation and inference rules remain the logical foundation of the replay.

## Verification

[Kernel log](rows-replay.log) · [Dependency signatures](rows-audit.json) · [Combined Lean input](rows-input.txt) · [Historical ledger](rows-history.json)

The [input](rows-basis.md) reaches 18 named definitions, the Parallel structure with its constructor, and 13 core logical declarations. It has lost both the earlier thinness condition and the dependency on the core definition of inequality. Counting definitions measures the vocabulary. The mathematical restrictions are in their bodies.

* The 22 modules introduce 110 theorems and nine definitions. All 119 axiom lists are empty. With the single model witness set aside the general dependency closure contains 5,108 declarations including 3,873 proofs and uses no constructed field model.
* Lean 4.29.1 checked 14,789 submitted declarations including 10,942 proofs and 250 additional generated recursors at trust level zero in a fresh kernel environment with zero imports. A corrupted proof was rejected. All three proof-recording checks covered the 10,942 proofs, retaining their hypotheses.
* The main closure contains no Mathlib, Drk, primitive quotients, opaque constants or axiom declarations. It avoids the [excluded modules](forbidden.txt), including the four-family classification. Elaboration uses the existing compiled workspace before the independent kernel replay.

## Historical statements

The original statement count remains **4,908 of 7,343** including conditional theorems and generated helpers. The remaining 2,435 comprise 2,271 unresolved types, 162 literal equalities of propositions and two search statements. Two independent supplements examine these gaps.

* [Equalities](equality/README.md) reduces the number of unchanged historical schemes from three to two for arbitrary universes and to one at a common level. Replacement tests still need proofs. The supplement does not discharge propositional extensionality.
* [Computations](numbers/README.md) verifies 17 direct conversions and 20 specializations at the historical types in the old environment. The new proofs replay independently at converted or generalized types. The original types have dependencies outside that replay, so no new original statement is credited.

The supplements refer to historical Mathlib and Drk definitions. The numbers supplement includes primitive quotients. Both are separate from the geometry proof.

## Rechecking

Use Python's standard library for a portable check of the saved audit evidence, assembled source, inventories, historical ledger, supplements and hashes.

```sh
python3 -B check_rows.py
```

For a fresh Lean replay use the installed toolchain and compiled workspace named in [lean.sh](lean.sh) and [lean_path.txt](lean_path.txt). The archive includes the pinned predecessor and replay evidence. It omits the compiled workspace and toolchain.

```sh
ulimit -s 65520
python3 -B replay_rows.py
python3 -B equality/replay_equality.py
python3 -B numbers/replay_numbers.py
```
