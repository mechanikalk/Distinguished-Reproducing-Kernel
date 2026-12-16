# The gap between the phase plane and the full fixed point

Start with [GapRecovery](GapRecovery.lean) for the positive result and
[GapEntry](GapEntry.lean) for the closed counterexample. All the files here
are in a new directory above the previously checked field and centre work.
The main statements quantify over an arbitrary table. There is no case
split over a list of geometries.

## Exactly what remains to be recovered

Fix an exact return `ReturnsAt K e f o` and write P for `Links K`. Four
existing requirements together are necessary and sufficient for an
orientation i with `InfiniteEquation (unionMeaning P e f i)`.
This is [complete_iff_fixed](GapRecovery.lean).

| Requirement | What is tested |
| --- | --- |
| `JointSymmetry K e f` | One motion works for every recovered orbit measurement. |
| `Continuity.Cover P e` | For every incident axial pair, an admissible observation reaches at least one endpoint. |
| `Continuity.Filled P e` | Every admissible source has an intersection point. |
| `PreservesTwo P e P` | Two such observations incident at each marked step have incident endpoints. |

An admissible source is the existing `Continuity.Source`, a printed fast
graph with a live realization and a generator. These are substantive
restrictions. In particular, coverage already implies that a generator
exists. The four tests need no field as input. No claim of logical
independence among all four tests is made here.

[realization_criterion](GapRealization.lean) removes the choice of
incidence. Given `WholeComparison K`, realization of the original
compact kernel for some incidence and some marks is equivalent to
finding return marks on K satisfying the four requirements above. If a
realization exists, its incidence agrees with P, and its unit and origin
agree with the return. [realization_exists_iff](GapFold.lean) reduces
existence over all types to the infinite equation with the earlier
`Sweep` requirement. Existence of a complete model with empty axiom
dependencies remains open.

### Orientation and the full rule list

* [complete_pair](GapRecovery.lean) proves that the same two opposite
  orientations, and only those two, satisfy each of the finite membership
  predicate, the infinite equation, the original kernel realization and
  the all-level support predicate on P. Both give the original direct
  laws for arithmetic, inverses, measurements and orientation.
* [checked_recovery](GapFold.lean) recovers each address and each listed
  rule. Its own output is absent from its premise list. The proof supplies
  a finite check, a point drawing of the instruction, and the later
  certificate addressing the checker. Every finite level is covered.
  Any nonempty interpretation of the same infinite instruction equation
  agrees pointwise in truth value with this interpretation. This
  uniqueness concerns truth values, and does not give an isomorphism
  between arbitrary carriers.
* [roots_side_profile](GapProjection.lean) offers a measurement test for
  the phase. For every fixed scalar b, one axial point y must work for
  **all** fixed scalars a. Its affine side quadrance from a must equal
  the sum of the side quadrances of a and b from the origin. This can
  be read from either compact measurement graph. It is equivalent to
  the centre condition on an orbit source. The earlier ground-field
  example precludes deriving it from exact return alone.

## Pinpointing the obstruction

Assume an orbit source, a representative of the adjoint on the plane
(`TwinRepresentative`), and a recovered phase frame
(`CoordinateRecovery`). Then **each of the following is equivalent to
the entire infinite equation** on the recovered incidence.

* The original address 13, the full `PointTests` bundle.
* The single original repair `Restore (meaning P e f i) 1`.
* The analogous implication for address 1 in the union of all levels.

The grid proposition is true in this frame. Its listed rule has exactly
one premise, address 16 (`PointGround`). That premise includes the
point tests. So a repair of the grid has substantial mathematical
content even though the grid itself has already been proved.
See [GapAddresses](GapAddresses.lean) and [GapRepair](GapRepair.lean).

### The concrete field and its complexification

The field used here is the earlier countable Pythagorean tower over the
rationals, with identity adjoint. It contains t with t² = 2.

1. [GapTower](GapTower.lean) proves that at every finite stage the
   nonnegative cone contains no square root of 2. At the rational stage
   there is no such root at all. In a strict quadratic step the imaginary
   coefficient of a purported positive root's square is zero. This
   forces one coefficient of the root to vanish. The cone condition
   then forces the new coefficient to vanish, reducing to the previous
   stage. A fourth root would have a square in the cone at a finite
   stage, so **no fourth root of 2 exists in Ground**.
2. [GapCells](GapCells.lean), [GapAdjoint](GapAdjoint.lean) and
   [GapTwin](GapTwin.lean) connect the relational operations to field
   arithmetic, conjugation and the plane motion. The recovered tests
   also apply to an equivalent presentation of incidence by
   [GapTransport](GapTransport.lean).
3. [GapContact](GapContact.lean) localizes the sign argument. A
   self-adjoint x with positive rational square has a fixed polar mate k.
   Observing either x or k forces x or −x to be a represented norm.
   The proof compares the bound with half the square and uses
   antisymmetry to rule out the small branch.
4. On a complexification of **any** admissible ground field with identity
   adjoint, this observation at x = (t,0) would make one sign of t a sum
   of two squares, hence a square by the ground field law. This gives a
   fourth root of 2. [GapRadical](GapRadical.lean) and
   [GapExample](GapExample.lean) therefore exhibit one incident pair
   missed at both ends in the constructed extension. Even changing all
   incidence and frame choices cannot realize its compact table under
   the earlier full kernel predicate.

[two_frame_obstruction](GapEntry.lean) places the gap in the original
rule list. The same missed pair works in both recovered orientations.

| Address | Original proposition | Result on this table |
| ---: | --- | --- |
| 1 | Grid and pencil tests | True. The repair fails because 16 is false. |
| 7 | Sparse tests | False. The contact condition fails. |
| 13 | Point tests | False. The same contact is missed. |
| 14 | Exclusion of a rectangle | True. The repair fails because 7 is false. |
| 15 | Fork | Its repair succeeds using 1 through 5. |
| 16 | Point ground | False. It includes 13. |
| Each level's next address, starting at 20 | Certificate for that level | False. A valid certificate would recover the original checks. |

This rules out the particular table as a complete solution. It remains a
closed witness for exact comparison, the centre condition and both phase
orientations. The proof uses the missing radical, so it gives no general
impossibility theorem for all countable models.

## Reproduction and audit

From this directory run

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The default checks the previous centre and field checkpoints, both
clean build archives, and the complete inventories. A rebuild also
recompiles in a fresh directory, repeats the kernel replays, and checks
the historical axiom comparison against [Scope.log](probes/Scope.log).

[GapReplay](GapReplay.lean) is the audit program. It separately rechecks
the following closures using Lean 4.29.1 in empty environments with
zero imports and trust level zero.

| Kernel replay | Submitted declarations | Theorems including dependencies |
| --- | ---: | ---: |
| Side quadrance criterion | 4,500 | 3,380 |
| Fixed-point recovery in both orientations | 10,843 | 7,885 |
| Obstruction in both orientations | 11,645 | 8,419 |
| All local mathematics | 11,709 | 8,479 |

Two independent clean builds produced byte-identical audit reports.
The last replay covers all 70 local theorems, two definitions
(`FixedCoverage` and `ConeGap`) and three compiler-generated match
functions in 15 mathematics modules. No declarations in these modules
are excluded. Neither Mathlib nor Drk occurs on the compiler path.
The inherited path still loads the earlier family search. No proof
dependency belongs to any of the [37 excluded modules](forbidden.txt).
The replays reject axiom declarations, quotient primitives, unsafe
and partial declarations. The proof checker is Lean's kernel.

The audit checks a further 8,479 proofs of membership on the same
constructed table, including the recording rule and the obstruction.
Many of these are **conditional theorems**. Recording the implication
does not establish its hypotheses. In particular, the table can
record the proof of its own failure of full realization.
This explains why a membership audit can pass even when the original
interpreted rule list fails.

The earlier existence and marked-isomorphism proofs tested in
[Scope.lean](probes/Scope.lean) still use `propext`,
`Classical.choice` and `Quot.sound`. They are outside these proof
dependencies. No claim is made here of constructing the complete
complex field, settling uniqueness of its analytic CH²/CP² pair, or
deriving Lean's type theory from the table.

See [theorem statements](theorems.json), the [audit](completion-audit.json)
and the [build receipts](foundation-progress.json).
