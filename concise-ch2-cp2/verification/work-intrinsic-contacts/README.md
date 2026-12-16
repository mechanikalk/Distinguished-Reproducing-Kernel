# Compact comparison from local paired observations

[The main theorem](ContactSolution.lean#L53) starts with an arbitrary type
X and ternary comparison K on X. The single frame e, f, o must satisfy
[Conditions](ContactCriterion.lean#L36). Write P for the incidence Links K,
and π for the first projection from flags to X. Here a flag is a point and
a partner related by the [coordinate adjoint relation](../work-native-polar-transport/NativePolarTransportTwin.lean).

The proof constructs a full marked solution on flags. Its comparison is
the exact pullback of the input table,

```lean
Table K π u v w = K (π u) (π v) (π w)
```

This equality holds by definition. The mathematical conclusions are that
π covers every input point, that the pullback is closed and has whole
comparison, and that the flag incidence realizes this graph with a full
basis. K itself satisfies whole comparison. The fibres above axial points
are singletons. For two other flags with the same projection the proof rules out
inequality. Literal point equality would be a stronger constructive result.

[Existence is equivalent](ContactSolution.lean#L73) in both directions.

- If any table passes the tests at one frame, some table satisfies both
  `Flow.ClosedTable` and `WholeComparison`. Its carrier can be the flags.
- If a closed table with whole comparison exists, that same table passes
  the tests at some frame.

No family enumeration, dimension parameter, classification theorem or
assumed field appears in the tests. This result concerns the internal
compact-dual criterion. Identification with the classical analytic CH²/CP²
pair remains open.

## Exactly what is supplied

All five requirements hold at the **same marks**. There are four for a
[function table](ContactCriterion.lean#L63).

| Requirement | Mathematical content |
| --- | --- |
| [OrbitSource](../work-native-orbit-return/NativeOrbitReturnRebuild.lean#L18) | A probe frame with contrast, axial coverage, orientation and swap tests, orbit separation, thin incidence rows and a solution of the path equation |
| [HasReturn](../work-native-role-return/NativeRoleDiagonal.lean#L34) | A value at (e,e) returns into the unit row by the specified back-projection |
| Diagonal uniqueness | Two outputs at (e,e) must agree. This is automatic for a function |
| [UnitStreams](ContactUnit.lean) | Every fast stream printed using the unit for both distinguished expression symbols has a point approached arbitrarily late at every positive rational tolerance |
| [Columns](ContactColumns.lean) | For each incidence of two axial points, one end admits the local test below |

A [column witness](ContactColumns.lean) includes a generator, a fast
printed stream, and a [machine emitting paired samples](ContactPaired.lean).
It excludes recurrent observations at every point known to lie outside
the specified column. The two coordinates of an observation use the same
stream before and after a turn. Their recurrence times may differ. The
quadrance graph used here is derived from P, e, f and o.

The generator is part of each column witness. The scalar recurrence
condition itself uses only P and e. The paired outputs need only be chosen
along the witnessing machine for that column. This is stronger than an
ordinary point stream. Its equivalence with an ordinary stream on flags is
[proved](ContactTransfer.lean). A global choice of a partner for every
point of X is absent from the hypotheses.

[The 11 input traces](probes/Inputs.json) list 144 declarations reachable
from Conditions. The [earlier test](../work-intrinsic-readings/probes/Inputs.json)
used 147. Counts include logical primitives, constructors and projections.
The current trace omits Relabel, MovesFrame, Determines, Distinguishes,
Recurrent, the earlier Selected predicate, Cube, Dual, grid restoration,
point tests, full closure and any of the family modules. It includes Flag,
Twin and Adjoint. These are definitions in terms of incidence.

## Why the restrictions work together

1. [Projection](ContactProject.lean) of a reading preserves its squared
   error bound using the trace and skew decomposition. This gives an
   actual self-reading recurrent point before any motion is constructed.
2. [Compiling the real part](ContactEncode.lean) takes the real numerator
   and common denominator of a finite expression to a word on the unit.
   [Speed transfer](ContactScalar.lean) verifies the required strictly
   positive rational slack. UnitStreams therefore gives recurrent scalar
   readings in every generator orientation.
3. [Rotation](ContactSpin.lean) preserves printing and speed. The two
   readings [assemble an observation](ContactExist.lean). Polar incidence
   and the column exclusion force a unique observation for the witness.
   [Unit-fixing maps](ContactPrint.lean) preserve real readings of printed
   expressions. [The column argument](ContactPin.lean) fixes each
   self-reading, including the other end of a polar pair.
4. In the [previous presentation](../work-intrinsic-readings/ReadingFixed.lean)
   rational separation was an extra test. [recovery_iff](ContactRecover.lean#L48)
   removes it on the original carrier, keeping the ordinary contact
   condition and a motion. [unit_iff](ContactUnit.lean#L68) also replaces
   recurrence in all orientations by the unit-only condition.
5. On flags the [exchange of partners](ContactFlag.lean) supplies a
   nontrivial motion from the contact condition. Applying it twice returns
   every flag exactly. [plane_iff](ContactPlane.lean#L36) proves that the
   unit and paired column tests are exactly full recovery on flags under
   DualTests. [conditions_iff](ContactCriterion.lean#L43) recovers those
   geometric tests from the orbit source and pins down agreement with K.
6. [Rational separation and norm comparison](ContactRational.lean)
   descend to the original points. Norm comparison here is double-negated
   comparability. [Both signed graphs](ContactSigns.lean) are closed on
   flags and exactly the compact sign has whole comparison. The exchange
   transposes the inputs for both signs, leaving output labels fixed.

## What descends to the original state

[unique_comparisons](ContactUnique.lean#L36) compares any two input tables
passing the tests, even across different point types. A relation total in
both directions preserves every comparison. For function tables the proof
also shows that corresponding inputs give corresponding outputs, unique
in the opposite fibre. The comparison gives a correspondence between the carriers.

[base_recovery](ContactSolution.lean#L35) and [original_iff](ContactCriterion.lean#L71)
distinguish two conclusions. At a passing frame, full recovery on X is
equivalent to a nontrivial incidence bijection on X fixing both marks.
For unmarked K, closure and whole comparison on X are equivalent to the
existence of a passing frame admitting such a motion. No proof here supplies
that bijection on arbitrary original representatives from the local streams
alone.

[Readback](ContactEntry.lean) records the input conditions, whole comparison,
closure of the paired graph, both sign tests, the recovered basis, the grid,
the infinite equation and every finite rule level in K. It also records the
conditions in the paired graph. The premises of any recorded implication
are retained.

## What remains unresolved

The [explicit field model](ContactBoundary.lean#L20) gives partners, whole
comparison, central roots, return and periodic motion. Its real reading
squaring to two still fails comparison with zero. At those marks the two
infinite tests cannot both hold, and no choice of generator yields full
recovery even after passing to flags. This does not decide which infinite
condition fails separately.

[Conditions implies WLPO](ContactSolution.lean#L84). For each Boolean
stream one obtains the disjunction that all entries are false or that this
is impossible. There is no claim of a witness index in the second case.
An unconditional construction of a passing table would also have to supply
that principle. Deriving the tests from nonemptiness or bare preservation
of relationships remains open.

## Verification and proof inventory

The [local inventory](theorems.json) contains 131 theorems from 27
mathematical modules. [The audit](contacts-audit.json) also records
eight definitions and six compiler-generated pattern matchers. The
[dependency inventory](probes/declarations.jsonl) lists the type, owner
and direct references for every submitted declaration.

| Replay | Input declarations | Proofs |
| --- | ---: | ---: |
| Reproduction on flags | 10,990 | 8,017 |
| Characterization of the tests | 4,884 | 3,462 |
| Counterexample and recording | 12,040 | 8,735 |
| Combined mathematics | 12,153 | 8,828 |

The four rows overlap. [The standalone reproduction proof](proofs/Reproduction.log)
contains 11,220 declarations after the kernel generates recursors.
[The combined run](proofs/Contacts.log) adds two membership proofs per
theorem, one in the explicit incomplete table and the other in every whole
realization, conditional on that realization. It contains 30,052 declarations
including 26,484 proofs.

Both clean builds gave byte-identical audit and proof files. Each replay
uses a fresh Lean 4.29.1 kernel environment with zero imports and trust
level zero. No axiom, quotient primitive, unsafe declaration or partial
definition is accepted. The reader program itself imports Lean to call
the kernel. Lean's rules and implementation remain trusted.

The inherited source build sees 37 [historical modules](forbidden.txt)
for the earlier family classification. The [replay](ContactReplay.lean)
checks declaration ownership and rejects those modules in every proof
closure. Mathlib and Drk are absent from the imports. The four historical
[controls](probes/Scope.log) still use propext, Classical.choice and
Quot.sound. The first two replays avoid the explicit field model. The
[checker](check_entrypoint.py) verifies the inventories and separately
checks that actual and unit_pins avoid all reliance on Mobile, Reflection,
MovesFrame, TwinRepresentative, Determines, Distinguishes or full limits.

Run from this directory to inspect theorem types, direct dependencies
or a shortest path in the actual proof graph.

```sh
python3 -B probes/query.py ContactsTest.reproduce
python3 -B probes/query.py ContactsTest.Conditions --list
python3 -B probes/query.py ContactsTest.reproduce --to ContactsTest.flag_motion
```

The first check below needs only the proofs directory and matching
toolchain. Set CONTACTS_LEAN_ROOT to its directory if necessary. The
second checks the [checkpoint](checkpoint.json), the [progress report](foundation-progress.json),
both build records and the inherited compiler inputs. The third also
regenerates all dependency traces, rechecks the standalone proofs and
produces a new clean build. Use only the pinned proof files with the reader.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
