# Direct selection from one comparison table

The two main statements are [direct_selection](CentreSelection.lean) and
[selection_by_geometry](CentreCriterion.lean). The point type is arbitrary.
No list of candidate geometries occurs in either statement or proof.

## What the proof tests

Write K(x,y,z) for the statement that a comparison of x and y has
label z. A motion transports both points and preserves every label.
Two transported points count as the same here if their incidence rows
agree. This distinction matters because copies of a point can be
indistinguishable.

1. **WholeComparison K** is the existing unmarked, exact comparison
   test. Its trials look for an origin, axial motion orbits and an
   exchange of directions. The joint comparison uses two directions.
   These supply substantive geometry. No numerical dimension, exponent,
   or scalar field is passed to the test.
2. **CentreRoots K** asks whether every motion commuting with all
   motions and squaring to the identity has a square root that also
   commutes with all motions. Commutation and squaring are evaluated on
   incidence rows. Only K appears as input. This is an additional
   condition whose independence is proved below.

[CentreBase](CentreBase.lean) introduces the three predicates
`CentralMotion`, `SquaresTo` and `CentreRoots`.
[CentreReadings](CentreReadings.lean) introduces `FourReadings` to record
two pairs of coordinates. These four definitions introduce no axioms.

## Results

* **Exact comparison alone.** `signed_rank` recovers the origin and the unit
  uniquely, forbids a global rescaling except by that unit, and gives two
  scalar coordinates for each distinguishable point. Every coordinate
  pair occurs. Unit spread is attained by a perpendicular pair. Every
  nonzero direction has a perpendicular, and no three directions have
  pairwise unit spread. This is the precise rank assertion.
* **The two signed tables.** For grid pairs (a,b) and (c,d), put
  t = ac† + bd† in the recovered scalar operations.
  [CentreHermitian](CentreHermitian.lean) gives K = (1 + t)³ and the
  unique partner (1 − t)⁻³. The partner is assigned zero at t = 1 by the
  project's total inverse convention. This distinct convention matters
  outside the analytic ball.
* **The centre.** From an `OrbitSource`, [CentreRoots](CentreRoots.lean)
  identifies the central motions with parallel incidence motions.
  The identity and antipode exhaust their involutions up to rows.
  `centre_roots_iff` equates the square-root condition with the earlier
  phase tests. [central_pair](CentreAction.lean) gives precisely two
  opposite central square roots of the antipode up to action on rows.
  Their images of the unit are interchanged by the adjoint. Both the
  quadrance and spread tables identify the same two marks.
* **Coordinates.** Fix either mark i. Each incidence row is represented
  by (a+ib, c+id) with a,b,c,d self-adjoint. Every such quadruple occurs,
  and two quadruples represent the same incidence row exactly when all
  four coefficients agree. `direct_selection` packages these consequences
  together with the return and readback statements.
* **Converse.** `geometric_realization` starts with any binary relation Q
  satisfying the existing `Start Q e f o` tests. For either measurement
  graph, ask for an i on the unit axis such that (o,e), (o,i) and (i,e)
  have the same measured label. Require the explicit compact cubic
  formula on all coordinate pairs. These conditions together are
  equivalent to `PhaseDatum K e f o` and Q agreeing with the edges
  reconstructed from K. In `selection_by_geometry` the incidence and
  marks are existential and the test uses derived quadrance. This
  converse uses the recovered cubic as a recognition test. The forward
  derivation of the cubic in `signed_rank` starts from exact comparison.

## Which conditions can be dropped?

[CentreFold](CentreFold.lean) proves that for an orbit source, exact
phase return is equivalent to the conjunction of three requirements.
`WithinHeight` means the unit diagonal has a reading along incidence
cuts. `FillsHeight` forbids a reading that can still be narrowed.
`CentreRoots` is the symmetry condition. All three omissions have
closed counterexamples in [independent_tests](CentreEntry.lean).

| Witness | WithinHeight | FillsHeight | CentreRoots |
| --- | --- | --- | --- |
| Shorter reading on the extension | yes | no | yes |
| Longer reading on the extension | no | yes | yes |
| Exact return over Ground | yes | yes | no |
| Exact return over Extension | yes | yes | yes |

The first two recover the same incidence and reconstructed height
table as the successful witness. `roots_fold` shows precisely what
survives reconstruction. `comparison_insufficient` disproves the
universal implication from whole comparison alone to the centre test.

On the plane of a field meeting the earlier `Fld` conditions,
`model_roots_iff` says the test is exactly the existence of c with
c² = −1 and c† = −c. The countable complexified witness passes. Its
ground field with identity adjoint fails. This leaves open which
stronger reproduction principle would force the phase and what
would yield analytic completeness. The theorem gives an algebraic
plane up to equal rows. The unique complete CH²/CP² geometry has
yet to be identified from the primitive datum.

## Audit

Run the following from this directory. The default verifies the sealed
artifacts and the preceding field checkpoint. The second command also
builds a new copy in a fresh directory and compares every audit entry.

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

Two clean builds with Lean 4.29.1 and warnings treated as errors
produced byte-identical audit reports. [CentreReplay](CentreReplay.lean)
is verification code. All 46 theorems and all four definitions across
13 mathematics modules are inventoried without exclusions. Each replay
starts with zero declarations, zero imports and kernel trust level zero.

| Replay | Submitted declarations | Theorems including dependencies |
| --- | ---: | ---: |
| Direct selection | 4,326 | 3,246 |
| Geometric converse | 3,094 | 2,325 |
| Closed witness | 4,973 | 3,572 |
| All local mathematics | 5,495 | 3,977 |

The elaborator still loads the earlier project through transitive
imports. [forbidden.txt](forbidden.txt) lists all 37 native modules of
the earlier family search. The audit checks the owning module of each
declaration in the transitive proof dependencies, including private
helpers. None comes from those modules. Earlier lemmas about different
run lengths on one geometry are used. Neither direct theorem uses the
concrete field models or the Nat, Int or List namespaces. The compiler
path contains no Mathlib or Drk. The replay rejects axioms, quotient
primitives, partial and unsafe declarations. Lean's kernel and its
type theory remain the checking foundation.

Only after replay, the kernel checks 3,977 further proofs of
`VerifiedBit constructedTable P`, one for each theorem in the combined
dependencies. The recording rule itself is among them. Recording uses
a checked proof of P and supplies no missing premise. See the
[theorem inventory](theorems.json), [audit](centre-audit.json) and
[build receipts](foundation-progress.json).
