# One comparison for both returned tables

[Input](ReturnOrbitCriteria.lean#L39) · [Recovery](ReturnOrbitResponses.lean#L39) · [Reference test](ReturnContactDiagonal.lean#L60) · [Axiom and dependency scopes](orbit-scopes.md) · [Local propositions](orbit-inventory.md) · [Complete proof inventory](paired-inventory.md) · [Historical audit](historical-statements.md)

The single mathematical premise of the recovery theorem is `oc_datum Q`. Here \(Q\) is a binary incidence on a type of labels. The [equivalence](ReturnOrbitCriteria.lean#L53) with the preceding contact datum keeps the same relation. The [marked equivalence](ReturnOrbitContact.lean#L75) even keeps the original reference \(e\), origin \(o\) and displacement \(M\). These results establish that the models have not changed.

## Which points can serve as references?

For a returned pair \(K,L\) on \(Q\), let \(o\) be its origin. The [diagonal theorem](ReturnContactDiagonal.lean#L60) gives a single geometric test. For each label \(x\), these observations are equivalent.

* Some simultaneous line symmetry carries \(x\) to a label it meets in \(Q\).
* The same kind of observation is possible in the link relation of \(K\).
* It is possible in the link relation of \(L\).
* \(x\) meets itself in the link relation of \(L\).
* \(L(x,x,o)\).

For the actual names of the points, the full criterion is

\[
  (\exists A,B,\ \mathrm{rf\_solution}(Q,x,A,B))
  \quad\longleftrightarrow\quad
  \mathrm{DistinctAxis}(Q,x)\ \land\ L(x,x,o).
\]

The axis condition says that for each point on this axis, no other label names its comparison row. A [construction with a duplicate name](ReturnProbeSeparation.lean#L74) proves why this matters. When all rows are separated, the diagonal alone suffices. The [selection theorem](ReturnOrbitReference.lean#L76) determines both tables at an eligible reference, up to pointwise agreement.

One can also read the test before constructing either table. A [single simultaneous symmetry](ReturnOrbitReference.lean#L62) supplies all the positive orbit comparisons. Any other simultaneous line symmetry that takes even one point to a point it meets agrees with this symmetry on every row. The input point in the second observation can be anywhere. The square of the selected motion fixes every row. There is no claim that all incidence symmetries coincide, or that every admissible incidence is equivalent to one particular analytic space.

## What is supplied

The [frame](ReturnOrbitContact.lean#L40) and the [match test](ReturnOrbitMatch.lean#L39) describe the following observations. Motions and bridges are relations, so names of equal rows can differ. A bridge is total and onto and preserves and reflects incidence. A paired motion acts along lines in both slots and preserves and reflects the full comparison table. It is simultaneous when both slots use the same motion.

1. Incidence is symmetric. A parallel displacement takes \(o\) to \(e\). Each step either starts at a label meeting \(e\) or ends at a label meeting a radial probe of \(e\). Parallelism compares agreement on each occupied direction.
2. Each label meeting \(e\) can be moved into alignment with \(e\) by a bridge.
3. A simultaneous line symmetry takes \(e\) to some \(u\) with \(Q(e,u)\). A transverse point \(f\) misses all probes radial to \(e\), and a bridge \(D\) takes \(f\) to \(e\).
4. For each radial target \(a\) other than \(o\), a paired motion \(H,J\) passes the two product orders test with \(D\) and \(H\). Move \(u\) by \(J\) to \(v\). Among labels sharing a transverse direction with \(e\), exactly \(a\) has an \(H\)-preimage meeting \(v\). The initial comparison \(Q(e,u)\) is shared by all targets.
5. For any two simultaneous line symmetries, relate the two endpoints obtained by applying them in opposite orders from the same start. After following that relation twice, some starting label and its result meet a common probe.

These are substantive constraints. Their joint derivation from bare reproduction and growth remains open. The input uses 15 project definitions and two structures. The count measures vocabulary. It does not count independent axioms.

## What is derived

* The [matching argument](ReturnOrbitMatch.lean#L55) forces the second image under \(H\) to be the target itself. It reconstructs all the old trials. Conversely the [factorization](ReturnOrbitCollapse.lean#L83) shows that the old trials supply matches starting with *any* occupied comparison at \(e\). The input can dispense with the arbitrary trajectory and its moving angular layer.
* The [contact argument](ReturnLocalAway.lean#L367) derives distinct marks, the empty row of \(o\) and alignment of every label. It supplies the reverse transverse observation where needed and proves that no contact can be sent to \(o\). In the stationary case a hypothetical offending contact leads to [four required columns](ReturnLocalAway.lean#L154) when only three distinct readings are available. These arguments precede the scalar chart.
* [Calibration](ReturnProbeOrbit.lean#L81) recovers the earlier observation after two steps of \(M\). The [obstruction](ReturnProbeFreeze.lean#L38) also matters. On a growing presentation one can change the reference and displacement, keep growth from the origin, the product test and all the match tests, yet admit a stationary point elsewhere. The new mark lacks the orbit comparison. This establishes a limitation about specified marks.
* [Two repetitions](ReturnSquareReturn.lean#L101) of the change between the two product orders suffice for the old simultaneous product condition. The proof uses the geometry forced by the frame. It first obtains commutation for squares. [Cayley transforms](ReturnSquareCayley.lean#L121) recover commutation with \(x+x^{-1}\) for a nonzero skew element \(x\). Applying the argument also at \(2x\) isolates \(3x\). The geometry supplies [nonvanishing of three](ReturnSquareCayley.lean#L37). This part uses the intermediate chart, so it is kept separate from the earlier frame reduction.
* The [recovery theorem](ReturnOrbitResponses.lean#L39) gives both cubic tables, the transported operations, a separated chart, two-sided inverses off zero, square roots on the reference axis, a unique uniform unit, point logic, agreeing quadrance and spread readings, an axial phase and the formal response at index \(3/2\). Both returned link relations reproduce the frame at **the same \(e,o\)**. The first motion translates by \(e\) on rows. Applying negation to its input gives the second motion, whose square fixes rows. Fresh comparisons in the history concern the normalized translation.

## Membership and limits

[Recording](ReturnOrbitClosure.lean#L41) keeps the three actual frames, operations, solution, diagonal criterion and reading law together at any two finite depths. The [unconditional witness](ReturnOrbitClosure.lean#L76) supplies one solution valid for all propositions and all pairs of depths. The [membership theorem](ReturnOrbitClosure.lean#L66) proves that for a fixed relation, universal recording of a proposition \(P\) over its solutions is equivalent to \(\mathrm{oc\_datum}(Q)\to P\). Recording by some solution over \(Q\) is equivalent to \(\mathrm{oc\_datum}(Q)\land P\).

Each recording starts with a Lean proposition at depth zero. Subsequent layers encode a verified unit reading retained in nonempty radial fixed states. Reading back a conditional theorem still leaves its antecedent to prove. This formal membership result uses Lean's inference rules. It does not bootstrap those rules or prove the input for an arbitrary relation.

The [completion obstruction](ReturnOrbitClosure.lean#L86) and [two solutions disagreeing on the interior test at twice the unit](ReturnOrbitClosure.lean#L94) survive this reduction. The fixed-incidence selection result leaves the uniqueness of a complete analytic CH²/CP² geometry open.

## Verification

All 89 new theorems and three definitions in 22 modules have empty axiom lists. [Each module](module-check.log) was elaborated separately using only its declared imports in a clean directory. The three kernel replays use Lean 4.29.1. They start with no imported modules and no constants at trust level zero, rebuild the required declarations, compare them to the source environment and reject a deliberately corrupted proof.

| Replay | Submitted declarations | Theorems | Additional recursors |
|---|---:|---:|---:|
| [Marked reduction](reduction-replay.log) | 525 | 388 | 8 |
| [Full input equivalence](criterion-replay.log) | 1,352 | 1,062 | 25 |
| [Full graph](orbit-replay.log) | 10,709 | 8,246 | 105 |

The two smaller replays agree exactly with the corresponding dependency sets in the full replay. Both omit natural numbers, Booleans, the cubic kernel formulas, the solution predicate and the final chart. The marked reduction also omits the intermediate `Spine` geometry. The full input equivalence and global uniqueness of the simultaneous action use that derived geometry. The larger tower uses natural numbers and Booleans, including in the statement of recording at finite depths.

The full kernel graph includes 10,814 declarations after generating recursors. It contains no axiom declarations, proof holes or quotient primitives. It uses no Mathlib or four-family classification results. Some excluded family-search modules occur in the predecessor elaboration environment. Their declarations are rejected in dependency collection. The abstract roots exclude concrete field models. Existence and the examples are separately checked with their model dependencies.

Of 8,246 theorem declarations, 5,698 are needed for recovery, 448 for other abstract proofs and 2,100 for additional proofs or examples. All 8,246 original types, including the registration theorem, were each checked as recorded on both faces of every solution at arbitrary independent finite depths. The generated membership checks are excluded from that count.

The [historical audit](historical-statements.md) verifies a separate ledger of 7,343 earlier names. It gives no new historical credit. It includes the earlier signatures and all 2,435 outstanding types, and distinguishes earlier repairs from proofs originally reported with empty axiom lists.

### Reproduction

The archive can be checked offline with `python3 -B check_orbit.py`. A fresh Lean run needs the pinned workspace toolchain and predecessor objects on the listed Lean path. The live history check also requires the 42 predecessor reports. Run from this directory.

```sh
ulimit -s 65520
python3 -B check_modules.py
python3 -B replay_reduction.py
python3 -B replay_reduction.py --criterion
python3 -B replay_orbit.py
python3 -B check_orbit.py --history
```

The offline checker rebuilds the source text, inventories and dependency closures from saved evidence and verifies the manifest. The Lean commands perform the proof checks. The audit checks for name collisions with earlier modules before loading the new files.
