# From crossings to a compact table

[Incidence.lean](proofs/Incidence.lean) is a standalone statement of the construction.
It compiles with Lean's implicit Init import. Start with an arbitrary point type X,
a binary incidence Q and marks e and f. A third mark i is used for finite expressions.
No field operations or measurements are arguments to these formulas.

## Which table returns?

[The direct theorem](CrossSelect.lean#L29) starts with a ternary relation K on any X.
Write P for the links recovered from K. Under the three conditions below, exact
agreement of K with the compact crossing cubic on P is equivalent to a return
at the unit diagonal together with uniqueness of its value.

| Condition | Mathematical content |
| --- | --- |
| [OrbitSource](../work-native-orbit-return/NativeOrbitReturnRebuild.lean#L18) | A probe frame, separated orbits, thin incidence and a solution to the path equation |
| [TwinRepresentative](../work-native-role-return/NativeRoleTwinContact.lean) | A bijection realizing the conjugate grid relation and fixing f |
| [Restore at 1](../work-intrinsic-decision/DecisionRepair.lean) | The grid rule recovers point ground, including finite drawing and rapid sequence tests |

The [return test](../work-native-role-return/NativeRoleDiagonal.lean#L34) asks that
some value t of K(e,e) satisfy TableReturnTo at t. This test involves the geometry
of the table. Merely observing a single entry does not suffice. The proof uses
the earlier orbit selection argument and shows that its result agrees entry by
entry with a new calculation from P. The input contains no assertion that K is
cubic. No field instance, list of candidate geometries, functional crossing or
complete table is supplied to this theorem.

[The joint conclusion](CrossSelect.lean#L44) gives whole comparison, uniqueness
against every return with the same links and unit, and one value for each finite
expression. [The unmarked criterion](CrossRecover.lean#L29) also proves that
a table is closed and whole exactly when its own links support a full marked
frame whose compact crossing graph agrees with that table.

## Drawing arithmetic

[CrossAt](proofs/Incidence.lean#L50) asks for a common neighbour whenever
one exists. Empty intersections use the origin. If the input rows agree,
the output must lie on the radial through the first input. Under the existing
marked recovery conditions `Three` and `Sweep`, every pair has an output and
all outputs have the same row. Distinct representatives can have equal rows.

1. [Addition](CrossAdd.lean#L65) uses the two vertical probes f and its diagonal
   polar. For nonzero x and y, the first eight crossings lift the inputs
   to the four positions (2x,1), (2y,−1), (2y,1), (2x,−1) in recovered coordinates.
   The next two find the chord poles. The last returns the axial sum. The proof
   covers equal inputs and cancellation. Zero inputs have explicit branches.
2. On the axis let m be the diagonal polar, with zero fixed. Away from zero
   and one the [square identity](CrossHua.lean) reads
   `x² + m(m(x) + m(1−x)) = x`. The two exceptional squares are fixed directly.
   [Polarization](CrossPolarize.lean) characterizes z = xy by
   `x² + y² + (z+z) = (x+y)²`. Cancellation of doubling follows from the geometry.
   [Inverse](CrossProduct.lean#L56) proves that a scalar is nonzero exactly when
   it has an inverse, unique on both sides.
3. [Subtraction, powers and Boolean operations](CrossPowers.lean) use the same
   diagrams. The idempotents are exactly the origin and the unit. Exponents
   here are Lean natural numbers. The bit operations are derived inside the
   geometry. Lean's own logic and recursion still check the reasoning.
4. [Pairing](CrossForm.lean) and the [two tables](CrossDual.lean) use these
   drawings. For a signed form F the [measurement](CrossMetric.lean) uses
   d = F(x,x)F(y,y), d nonzero, td = F(x,y)F(y,x), t + q = 1. This determines
   spread t and quadrance q uniquely on exactly the recovered domain.
   At a pole the reciprocal table uses the origin. Measurement excludes that pole.

[Comparison](CrossRecover.lean) preserves both signed tables, both readings
and their domains under the same total correspondence between full frames.
This is a statement about relations and allows multiple representatives of a row.

## What remains conditional

* [Three](../work-native-intrinsic-recovery/NativeLocalDirect.lean#L19) is the
  conjunction of the recovery rules numbered 15, 1 and 14. These carry real
  geometric and convergence content. [Sweep](../work-native-direction-recovery/NativeDirectionIncidence.lean#L35)
  is the orbit condition used to reach the axis. The joint conditions above
  supply both. Their derivation from a bare nonempty invariant relation remains open.
* [Pointwise recovery](CrossRecover.lean#L43) proves existence for each pair
  and uniqueness of each finite expression value. [Uniform recovery](CrossTrace.lean#L60)
  identifies a single evaluator for all expressions with the earlier Uniform
  condition under Three and Sweep. A global function B realizing CrossAt is
  sufficient to build that evaluator. No selection of such a function from
  the pointwise results has been proved.
* [Construction](CrossClosure.lean#L44) needs only Three and such a B. It
  derives Basis.Full, constructs both signed closed tables, recovers the input
  incidence from both, selects the compact sign by whole comparison and
  reproduces it on its own links. [Completion](CrossClosure.lean#L57) also
  upgrades an InitialTable with this operation to a closed table. InitialTable
  already includes agreement with a signed recomputation. The direct theorem
  takes the separate orbit route described above.
* These hypotheses imply the weak limited principle of omniscience
  [WLPO](CrossClosure.lean), deciding for every Boolean sequence whether all
  entries are false. [The concrete witness](CrossEntry.lean) passes whole
  comparison and fails the full compact criterion. Existence of a full model,
  identification with classical CH²/CP², and elimination of the logical
  foundation by recording proofs are all open.

## Verification

Run in this directory with the pinned Lean 4.29.1 toolchain.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The first command is independent of the source project. The checker itself
uses Lean's API. It starts each proof replay with zero declarations, imports
and trust level, and rejects axiom, quotient, unsafe and partial declarations.
It also compiles the standalone file and compares the types and bodies of all
30 definitions and the six expression grammar declarations against the combined
proof. Use only the pinned local binary files with the matching compiler.

| Replay | Checked declarations | Proofs |
| --- | ---: | ---: |
| Selection.proof | 4,114 | 2,808 |
| Crossing.proof | 29,220 | 25,710 |

The second command verifies the two clean builds, predecessor pins, matching
reports and exact inventories. The third repeats compilation and both standalone
checks. [The inventory](theorems.json) lists all 75 local theorems in the
25 mathematics modules. They and the 24 new definitions have empty axiom lists.
[Formula dependencies](probes/Formulas.json) contain the 24 definitions, six
earlier incidence predicates, finite expression syntax and core Lean primitives.
Only CrossPower mentions Nat. The equivalence proofs use the earlier results
about arithmetic reconstructed from the incidence conditions.

The combined replay checks 11,837 submitted declarations and 243 generated
recursors. For each of its 8,570 theorems, including dependencies, it then
checks two membership proofs. One uses the concrete table, the other applies
conditionally to every whole realization. Each uses the existing proof of
the proposition. Recording preserves the hypotheses of a conditional result.

No Mathlib or Drk module is imported. The development build still loads 37
legacy family-search modules through the predecessor. [The audit](CrossReplay.lean)
rejects every declaration from those modules in each proof closure. The direct
and construction proofs also exclude the constructed field models.
[The scope probe](probes/Scope.log) distinguishes four older results relying on
standard axioms from these new results. The checker programs themselves are
outside the mathematical inventory.
