# What follows from relational return?

[Entry point](ReturnLocalRecord.lean#L48) · [Premise audit](local-premises.md) · [Limits](ReturnLocalExamples.lean#L50) · [All statements](local-inventory.md) · [Definitions](local-inputs.md)

## The result

For any binary relation \(Q\) on a type of labels, Lean proves

\[
  \mathrm{lm\_datum}(Q)
  \ \Longleftrightarrow\ \mathrm{pj\_datum}(Q)
  \ \Longleftrightarrow\ \exists e,K,\ \mathrm{rf\_solution}(Q,e,K,\mathrm{cs\_face\_other}(K)).
\]

The [first equivalence](ReturnLocalDatum.lean#L93) and the [direct characterization](ReturnLocalRecord.lean#L48) remove the need to supply a second space, a correspondence to it, a choice of polarity or a separate family of dilations. The new input defines the same class of incidences. The tests still quantify over all relevant motions.

[At a fixed admissible unit](ReturnLocalRead.lean#L70), the two tables are determined entry by entry. [Either face](ReturnLocalRecord.lean#L53) gives the same object and both link relations satisfy the local test at that unit. [Their quadrance and spread readings agree](ReturnLocalRead.lean#L79). The [origin is unique](ReturnLocalRead.lean#L96), admissible references form one orbit under incidence correspondences, and the column motion has unique outputs up to equality of rows. This does not give a single preferred label in every presentation.

## What remains inside the datum

The [input](ReturnLocalDatum.lean#L50) asks for two marks \(e,o\) and a relation \(D\) on the original labels. Write \(P(x,y)\) for the existence of \(t\) with \(D(y,t)\) and \(Q(x,t)\). This applies a motion to the second argument. All subsequent tests use \(P\).

1. Both \(Q\) and \(P\) must be symmetric. The motion \(D\) must be total, onto, preserve alignment with every direction and preserve \(Q\) when applied to both arguments.
2. There must be a parallel displacement from \(o\) to \(e\) preserving the incidence comparisons that define parallelism. One pair of displaced points must meet a common transverse direction missing the reference axis. For each displacement, either the source meets \(e\) or the target meets that axis.
3. [Turns fixing the common mark](ReturnLocalCarryOrigin.lean#L50) must carry each label onto the reference direction. Each radial label other than \(o\) is reachable from \(e\) by a paired line motion and is distinguished by its row.
4. [Paired motions](ReturnLocalBase.lean#L49) cover the labels in both directions and preserve every comparison made using a paired line motion. Some such pair must fix the reference direction and every direction missing its axis while moving at least one direction.
5. For each such pair whose first motion fixes the reference direction and moves some direction, all fixed directions outside the reference must align with one another.
6. If the first motion fails to fix the reference direction, it must fix some live direction.

These are simultaneous constraints. They contain no supplied scalar field, numerical scale, arithmetic, cubic, coordinates, family classification or completeness principle. They do impose incidence and motion properties. A derivation of all six requirements from preservation of earlier relationships and creation of fresh ones remains open.

## How the reconstruction works

Symmetry forces the [square of the column motion](ReturnLocalTwist.lean#L71) to restore each row. With the remaining tests its [global action](ReturnLocalSign.lean#L81) is either identity up to rows or negation. The [common fixed mark](ReturnLocalCarryOrigin.lean#L145) has an empty incidence row. The [reference bound](ReturnLocalPivot.lean#L116) forces commutativity on the reconstructed plane. The full bound then follows. These proofs use joint constraints.

[Before the last motion test](ReturnLocalFeedback.lean#L65), one can already build a separated space of rows satisfying the earlier starting condition. In that setting the final condition is equivalent to a [column test](ReturnLocalFeedback.lean#L77) which also works with repeated labels. For every output \(z\) at \((x,e)\), one must find a single \(y\) with outputs \(u,v\) at \((y,e),(e,y)\) such that every paired line probe sees the same thing on \((z,e)\) and \((u,v)\). The tables in this alternative test are reconstructed from the incidence and the unit. The original input does not mention either table.

On the separated chart the same condition is equivalent to [finite extension with storage](ReturnLocalFeedback.lean#L88). This requires a fresh bound and distinct new representatives storing the readings of all pairs of emitted values, in addition to keeping the old step. [An example](ReturnLocalExamples.lean#L70) satisfies the preceding chart tests, ordinary expansion, a unique uniform unit and every tested \(3/2\) response but fails this condition.

## What is still open

[Two solutions on different incidences](ReturnLocalExamples.lean#L50) disagree on whether twice the unit occurs from two interior arguments on the reciprocal face. [Another result](ReturnLocalExamples.lean#L61) exhibits an admissible incidence with unbounded unit marks where the joint completion criterion fails. That criterion requires a common point for each nested halving family and representation of every nonnegative idempotent comparison state. Selection of the complete analytic CH² and CP² spaces cannot be concluded from this datum alone.

[Recording](ReturnLocalRecord.lean#L67) carries the premise readback and the reconstruction equivalence through any finite recording depth in either table. It carries proved propositions with their conditions. It supplies no rule for removing an unproved condition or justifying Lean's own inference rules.

## Verification

The [audit](local-audit.json) expands the formal input to 38 declarations, compared with 52 for the previous presentation. This counts dependencies, including logic and constructors. It is not a count of independent assumptions. The 23 expanded predicate bodies, the parallel displacement structure and the remaining logical primitives appear in the [premise audit](local-premises.md).

* There are 91 new theorems and 11 new definitions in 16 modules. Every axiom list is empty.
* The abstract results reach 6,795 declarations and do not use the concrete field models or the completion tests. The 714 declarations for incidence reconstruction and commutativity in the readings scope also avoid Lean natural number arithmetic. Some larger proofs use natural numbers, for example for finite iteration.
* The [kernel replay](local-replay.log) includes the three closed examples. It submits 9,989 declarations, including 7,621 proofs, with 105 additional generated recursors. The fresh environment checks all 10,094 declarations with zero imports at trust level zero. A corrupted proof is rejected. A second build in a temporary folder without local object files produced identical combined input, log and audit.
* No Mathlib, quotient primitives, opaque declarations, proof holes, classical choice or propositional extensionality occur in the replayed dependency closure. Elaboration uses the predecessor project and Lean 4.29.1. Kernel checking still relies on Lean's underlying type theory and implementation.
* The [historical ledger](local-history.json) retains 4,908 of the 7,343 earlier entries. The 2,435 outstanding entries comprise 2,271 open types, 153 filtered entries, nine open repaired entries and two search entries. The comparison with old expressions in the earlier archive has a different environment. This replay does not certify the entire historical project.

For an offline audit of the saved declarations, inventories, integrity hashes and nested archives, run

```sh
python3 -B check_local.py
```

For a fresh elaboration and kernel check in the separate workspace with the predecessor object files on its Lean path, run

```sh
ulimit -s 65520
python3 -B replay_local.py
```
