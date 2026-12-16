# Selecting the compact comparison without a family list

Start at [compact_unique](AlignReturn.lean#L71). Take arbitrary types X and Y
and ternary relations K and T on them. Suppose each satisfies the existing
`Flow.ClosedTable` and `WholeComparison` predicates. There exists a relation
G between X and Y covering every point on both sides such that

    G x p ∧ G y q ∧ G z t  ⇒  (K x y z ↔ T p q t).

This is uniqueness up to a total correspondence preserving every table
entry. Different representatives of one row may be related to the same
point. No enumeration of possible spaces, field, chosen frame, or comparison
map is supplied to this theorem. It neither produces a bijection of arbitrary
representatives nor asserts a unique unmarked symmetry.

## How the two signs are selected

* [closed_tables_iff](AlignRaw.lean#L53) proves the exact classification.
  For two closed tables a total correspondence of this kind exists **if and
  only if** the truth values of `Pole` agree. A pole means that some constant
  row has value a, and the entry at (a,a) has a value that is itself a
  constant row. This test uses the ternary relation alone. Preservation of
  the pole under a total correspondence needs no analytic hypothesis.
* [whole_no_pole](AlignReturn.lean#L29) excludes a pole from whole
  reproduction alone. The proof recovers the non-self-incidence of every
  point on the comparison's own links. For closed tables the converse
  holds as well.
* [closed_pair](AlignReturn.lean#L78) constructs both signed tables on
  the incidence recovered from any closed table. Both are closed. The
  compact sign alone satisfies whole reproduction. The supplied table
  agrees with one of these two, entry by entry. Thus **if any closed
  table exists**, both classes occur, and exactly one class returns.
  The split into two signs comes from the existing definition of
  [recomputation](../work-native-projective-closure/NativeSeedCubeCalibration.lean).
  The result does not derive the allowed forms of recomputation from an
  unrestricted symmetry principle.

## Why the comparisons agree

1. [Approx](AlignBase.lean) pairs two limits admitting common finite
   drawings at each numeral. [AlignSample](AlignSample.lean) uses a single
   index beyond both independently obtained tail bounds. There is no
   simultaneous selection of representatives over all indices.
2. [AlignOperations](AlignOperations.lean) proves closure under addition,
   multiplication and conjugation. [AlignBound](AlignBound.lean) transports
   a bound on finite drawings. [AlignOrigin](AlignOrigin.lean) derives
   equivalence of the zero tests by separation.
3. [AxisFraction](AlignFraction.lean) clears denominators before testing
   whether one plus the Hermitian pairing vanishes. This includes polar
   mates without requiring an inverse continuity postulate. It proves
   [incidence agreement](AlignIncidence.lean) and
   [row rigidity](AlignPartial.lean) on the common domain. Neither
   direction of full coverage is needed here.
4. For two whole realized tables, [realized_same_iff](AlignIncidence.lean#L49)
   reduces `SameTable` to receiving each other's live fast observations.
   Equivalently, the same streams have endpoints in the two planes
   ([swept_streams_iff](AlignLimits.lean)). If one side is full, the
   other agrees exactly when it is full. [AlignCofinal](AlignCofinal.lean)
   shows that a realized cofinal subsequence for each fast code suffices.
5. [full_rigidity](AlignUnique.lean#L43) gives one correspondence for
   both signs, including their metric domains, quadrance and spread.
   After the marks are matched, saturating any comparison by replacement
   with equal rows gives precisely the endpoint correspondence.
   [AlignTransport](AlignTransport.lean) also recovers the first mark
   and incidence from an entry-preserving relation matching the other
   two marks.

## What remains conditional

[Flow.ClosedTable](../work-native-intrinsic-limits/NativeFlowDual.lean)
includes population, uniqueness of the constant-row value, readiness
at suitable marks for every constant row, and exact recomputation.
Readiness already requires the initial row tests and limits of printed
graphs. [closed_return_iff](AlignRepair.lean) eliminates the auxiliary
realization from the joint criterion. At some return marks e,f,o and
phase i, for P = Links K, the remaining tests are

* `TwinRepresentative P e f`,
* `Restore (meaning P e f i) 1`,
* existence of an endpoint for **every** printed fast graph at e,i.

The last condition includes graphs for which no sequence of point
representatives has been selected. Passage through the operations follows
from these tests. The last condition has not been proved for all realized
whole tables. The earlier [decision result](../work-intrinsic-decision/README.md)
still applies to any compact realization obtained here.

[whole_without_closure](AlignEntry.lean) is a checked counterexample to
dropping analytic closure from the hypotheses and then inferring it.
The previous constructed table satisfies whole reproduction, has no pole
and fails closure. It already fails realization, so this example does
not separate whole **realization** from analytic closure. Existence of a
closed table with no further hypotheses, and identification with the
classical complete complex CH²/CP² spaces, remain open in this proof chain.

[compact_readback](AlignEntry.lean) records the hypotheses and the
comparison theorem inside each closed compact table, together with the
original infinite equation, all addresses and every level assertion.
Recording a conditional proof preserves its premises. It does not turn
a proof of an implication into a construction of its antecedent.

## Verification

Run from this directory.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The first command needs only [proofs](proofs/) and the pinned Lean 4.29.1
toolchain. It checks digests, loads the locally generated declaration data
and checks every proof body from an empty kernel environment at trust level
zero. The reader imports the compiler library for its own implementation.
Neither checked environment imports any module. The files use Lean's
binary serialization. Use only the locally generated, pinned files.

| Standalone file | Declarations checked | Proofs checked |
| --- | ---: | ---: |
| Compact.proof | 7,089 | 4,953 |
| Alignment.proof | 29,022 | 25,548 |

The second command verifies the two clean builds and their inherited
inputs. The third repeats the build and checks both standalone proofs.
[theorems.json](theorems.json) lists the exact 77 new theorem statements
and their empty axiom lists. The 16 mathematics modules introduce two
definitions and Lean generates one pattern matcher. The checker programs
are outside this inventory.

The combined replay includes 11,748 submitted declarations and 242
regenerated recursors. For each of 8,516 theorems it checks two further
proof terms, one for membership in the incomplete constructed table and
one conditional on any whole realization. This accounts for the 17,032
extra declarations in the larger file. The compact uniqueness file has
no constructed field model dependency.

The ordinary source build inherits 37 legacy family-search modules on
its import path. [AlignReplay](AlignReplay.lean) rejects any actual
dependency on any declaration from those modules, including private
helpers. There are no Mathlib or Drk imports. Neither replay uses
`propext`, `Classical.choice`, `Quot.sound`, a quotient primitive, a
placeholder, or a declared axiom. Lean's type theory and kernel remain
the checking foundation. [Scope.log](probes/Scope.log) separately shows
the axiom lists of four older, stronger or differently scoped statements.
