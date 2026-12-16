# What the compact comparison forces about logic

[DecisionEntry.lean](DecisionEntry.lean) is the entry point.
`existence_requires_decision` starts with the existence of **one** whole
comparison table that realizes the original kernel predicate. Its
conclusion is the weak limited principle of omniscience (WLPO).

For any sequence of bits, either every bit is false or it is impossible
that every bit is false. The second alternative supplies no index.
The disjunction lives in Lean's `Prop`. The proof extracts no Boolean
program that decides the question.

## From one contact to the infinite question

1. In [DecisionObservation](DecisionObservation.lean), the whole
   comparison and realization together supply the sweep. On the recovered
   axis the unit is a norm, and a represented norm can be incremented by
   one. Two increments give a point with squared norm 3. Here the third
   numerical mark means the numeral 3, distinct from the frame mark i.
2. A finite Gaussian code for such a point would give natural numbers
   satisfying `a² + b² = 3d²` with `d > 0`. Squares modulo 3 force
   first a and b, then d, to be divisible by 3. Descent rules this out.
   [DecisionNorm](DecisionNorm.lean) gets the equation from the actual
   multiplication and norm diagrams. [DecisionThree](DecisionThree.lean)
   proves the descent. The polar mate cannot have a finite code either,
   since the mate operation on finite codes would then give one for the
   first endpoint.
3. The incidence test in `Three` requires that at least one endpoint be
   reached by a live rapid observation U. Its limit x differs from
   every U(n). The local representation of 3 suffices for this step.
4. [DecisionStop](DecisionStop.lean) follows U until the first true bit
   and then keeps that sample. The modified observation is still rapid.
   It uses an existing point at each step. The completion clause supplies
   a limit y. The equality y = x holds exactly when every bit is false.
   The axis tests give the disjunction y = x or y ≠ x.
5. [DecisionGeometry](DecisionGeometry.lean) proves a common geometric
   reading on the incidence recovered from a return table. There is one k,
   fixed before the bit stream is supplied, for which all the following
   conditions agree.

| Test | Positive result |
| --- | --- |
| Binary input | Every bit is false |
| Limit | y = x |
| Kernel | K(k,y) has the origin as its value |
| Compact quadrance of k and y | The unit |
| Compact spread of k and y | The origin |
| Unique representing bit | The recovered unit |

No finite prefix suffices at the all-false input. For every N,
[DecisionScope](DecisionScope.lean) constructs inputs agreeing below N
whose readings are respectively the unit and the origin. Consequently,
any function selecting the correct point for all inputs fails the stated
prefix continuity condition. The result concerns infinite bit streams.
It neither derives excluded middle for arbitrary propositions nor proves
a metatheorem of unprovability in Lean.

## Existence and recovery

The exact global equivalence `repaired_source_exists_iff` reduces
existence of a whole realized table to existence of an orbit source L
with both an adjoint representative and a repair of grid address 1.
The return table in this direction is `HeightTable L`. An orbit source
can have a different height, so using L itself here would need a further
proof.

[DecisionRepair](DecisionRepair.lean) removes the previous
`CoordinateRecovery` premise. At an orbit source with the representative,
the repair supplies the finite drawings from address 16, in particular
the image of the phase mark under conjugation. The unmarked mirror must
take that mark to the supplied opposite. The same address supplies the
point tests, including completion and coverage. The original infinite
equation follows, and it recovers the coordinates. The grid repair
therefore remains a substantive requirement.

The earlier concrete table has the source and representative. With its
original unit and second mark, [no_grid_repair](DecisionEntry.lean)
rules out **every** candidate for the phase mark i. The table is useful
for checking membership and demonstrates why full existence still matters.

## Geometry and uniqueness

[DecisionMetric](DecisionMetric.lean) proves `CompactMetric` under
either `Three` with a sweep, or `WholeComparison` with a realization.
This gives the row metric laws, definiteness, no self-incidence and the
bounds on compact quadrance and spread for all pairs. Point metric laws
are equivalent to stability of equality, meaning that a proof refuting
inequality suffices to prove equality. Actual bijections taking every
point to the axis imply stability. For correspondences the exact extra
condition is that each point has some transport to the axis whose chosen
image has just that point as preimage.

[DecisionLoop](DecisionLoop.lean) examines the weaker, unswept
`Three` statement. A self-incidence gives two reached coordinates that
can never both equal a pair of simultaneous finite samples. Stopping
both at the same input bit would imply WLPO. Refuting WLPO would thus
give the row metric laws there, but would also rule out the required
sweep. This is a boundary result only.

For arbitrary marked solutions,
[DecisionCompare](DecisionCompare.lean) proves a necessary and sufficient
condition for the same scalar comparison table.

* Each fast code with a live point stream in the first plane has a
  limit in the second, tested one sample at a time.
* The same holds in the reverse direction.
* Incidence agrees for grids with coordinates related by these shared
  limits or their axial polar mates.

The two transfer conditions avoid requiring a choice of an entire stream
in the receiving plane. The incidence condition detects zero by comparing
the grids (x,−1) and (1,1). Together the three conditions give a marked
correspondence unique up to equal incidence rows. [DecisionSigned](DecisionSigned.lean)
and [DecisionMarked](DecisionMarked.lean) transport both the compact
cubic and the reciprocal partner with the same correspondence, including
the zero branch. The output is unique on the receiving axis for each sign.

Under stable equality on both carriers, `endpoint_isomorphism_iff`
characterizes the original function-valued conclusion. It also requires
assembling the endpoint relation into a function and equality of all
such functions. Neither this assembly nor the joint endpoint tests
have been deduced unconditionally from the two solutions.

## Scope of the foundations claim

The proof uses Lean's dependent type theory and its natural numbers
and Booleans to quantify over the original observation codes and the
external bit stream. The arithmetic and metric operations on points are
the ones recovered from incidence. No candidate list of geometries or
exhaustiveness premise appears in the proofs.

The [historical comparison](probes/Scope.log) checks the four earlier
exceptions. The earlier proofs of `Three.row_laws`,
`Three.metric_iff_stable`, `solution_exists` and `solution_isomorphism`
still depend on `propext`, `Classical.choice` and `Quot.sound`.
The stronger compact premises suffice to reprove the two metric results
here. The unrestricted historical statements have not all been recovered.
An unconditional complete analytic model, unique identification of
CH²/CP² and elimination of the metatheory remain open.

## Rechecking and proof membership

Run in this directory with the fixed Lean 4.29.1 toolchain and the
previously checked sources in their original locations.

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The default verifies the pinned predecessor, the fresh build archives,
the inventories and the probes. The second command also runs the
compiler and the kernel replays in a new directory.

| Empty kernel replay | Submitted declarations | Theorems in the closure |
| --- | ---: | ---: |
| Binary decision from full realization | 3,559 | 2,533 |
| Metric and logic from grid repair | 10,853 | 7,889 |
| Incomplete witness, all phase marks | 11,630 | 8,399 |
| All local mathematics | 11,752 | 8,501 |

Two independent clean builds produced byte-identical reports and probe
logs. The combined replay includes all 80 local theorems, seven
definitions and two generated match functions in 13 mathematics
modules. The kernel also generated 243 extra recursors.
[DecisionReplay](DecisionReplay.lean) is a separate audit program.
It starts each replay at trust level zero with zero imports and rejects
any dependency on axiom declarations, quotient primitives, unsafe or
partial code. The compiler transitively loads the 37 older
[family-search modules](forbidden.txt), but they contribute no
declaration to any of the proof closures. The import inventory contains
neither Mathlib nor Drk.

After replay the checker constructs and type-checks two further proofs
for **each** theorem in the combined closure, including the recording
rules themselves.

* The concrete table records the theorem by `FieldModel.verify_proof`.
* `record_in_solutions` proves membership for every whole comparison that
  realizes the original kernel. This is a universally quantified
  implication. It uses the original checked theorem directly.

There are 8,501 membership terms in each scope. Neither check grants
the premises of a conditional theorem. The concrete table records its
own failed grid repair, and the universal scope does not assert the
existence of a complete model.

See [theorem statements](theorems.json), [kernel audit](decision-audit.json),
[build receipts](foundation-progress.json) and [the prior checkpoint](../work-intrinsic-completion/README.md).
