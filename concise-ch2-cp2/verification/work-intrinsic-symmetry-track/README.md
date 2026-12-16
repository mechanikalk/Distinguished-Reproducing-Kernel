# Recovering a plane from a return of directions

[Criterion](SymmetryTrackPeriod.lean#L82) · [Two coordinates](SymmetryTrackRank.lean#L61) · [Operators](SymmetryTrackOperators.lean#L58) · [Closed example](SymmetryTrackEntry.lean#L93) · [All new statements](track-inventory.md) · [Expanded inputs](track-basis.md)

## What changed

Start with a type of points and one binary incidence relation \(Q\). The [new criterion](SymmetryTrackPeriod.lean#L82) asks for two points, a reference \(e\) and an origin \(o\), satisfying three tests. The [equivalence](SymmetryTrackPeriod.lean#L93) proves in both directions that this is exactly the class of incidence relations of the earlier returned tables satisfying **cl_datum**. It does not invoke a classification by four families.

There is no transverse reference point in the criterion. The criterion supplies no grid, table of values, arithmetic, exponent, prescribed number of coordinates, or period for the return of directions. The proof recovers the earlier geometric and table conditions. The [closed witness](SymmetryTrackEntry.lean#L93) shows that the tests can hold without a field or a graph as a theorem premise.

## What the tests say

A live point has a row that cannot be silent. Here silent means having no incident neighbor. A point \(t\) is radial to \(x\) if it equals \(x\) or the two have no common neighbor. The direction of \(x\) includes all points sharing a row with a radial point. Say that \(y\) is **quiet relative to** \(x\) if no radial point of \(x\) is incident to \(y\).

1. The [environment](SymmetryTrackGlobal.lean) requires symmetry of \(Q\), thinness (the same row implies double-negated equality), a silent origin and a [normalized displacement](SymmetryTrackFill.lean). This motion preserves parallel comparisons, takes a neighbor of \(e\) to \(o\) and \(o\) to \(e\), and preserves readings in every live direction quiet relative to \(e\). Every point can be moved onto the direction of \(e\) by a symmetry of the probes. For every point we must also exhibit a hit in the radial set of \(e\) or rule out every such hit. This last alternative is substantive in constructive logic.
2. For [return of directions](SymmetryTrackLayer.lean), the first layer contains all points quiet relative to \(e\). The next layer includes everything quiet relative to any live point of the preceding layer. Some positive layer must contain \(e\) and have **all** its points aligned with \(e\). One path back to \(e\) would be insufficient. Positive iteration is expressed by closure under the step, without a natural number in the input.
3. A separate paired motion test **rl_round** does specify two applications. For every radial target other than the origin, there must be an intermediate point such that the endpoints obtained by applying the same motion twice via that point are exactly the singleton target. The motion belongs to a pair preserving the probe comparisons in both orders. This test implies the weaker single motion test **rl_once**. The latter requires a motion from the reference that singles out each such target even among points with the same row.

## Why two coordinates emerge

The first two tests and **rl_once** [suffice for a chart](SymmetryTrackPeriod.lean#L60). A returning layer yields a live point \(f\) quiet relative to \(e\). The displacement makes this silence reciprocal and excludes \(f\) from the direction of \(e\). Every layer either contains \(f\) or contains all points quiet relative to \(f\). A returning layer rules out the first case. Hence [two steps already suffice for containment](SymmetryTrackLayer.lean). The probe symmetries extend that conclusion to every live point. Recovering the chart supplies the reverse inclusion.

* [One step](SymmetryTrackAlternation.lean) is the zero condition for the recovered Hermitian pairing. A live point never lies in its own first layer.
* [Two steps](SymmetryTrackPeriod.lean#L51) give exactly the original direction. All later layers alternate between these two sets up to pointwise equivalence. This is a period for sets of possible endpoints. It need not trace an individual point back along a unique path.
* [Orthogonal rank](SymmetryTrackRank.lean#L45) is two. Each live point has a live perpendicular. Only the origin is perpendicular to both. Each pair of radial coordinates occurs, every point has coordinates, and two coordinate pairs agree precisely when their points have identical rows.

These conclusions are conditional on the simultaneous tests. A bare symmetry of a relational table does not supply the normalized displacement or the return condition.

The input audit follows the definitions reachable from **sx_datum**. The list shrank from 42 definitions and five structure signatures in the previous binary criterion to 19 and two. This counts named dependencies of the criterion, including logical combinations written as definitions. It is neither an axiom count nor a minimality result.

## The unit, the table and the two operators

The [comparison table](SymmetryTrackDual.lean#L36) is given directly by **Dual Q e true**. Its inputs no longer name the transverse direction or the origin. Lean verifies that it gives back \(Q\) and that its readings recover projective quadrance and spread. The formula for Dual uses a cubic. Its use here is justified by the equivalence to the earlier construction. The [degree check](SymmetryTrackDual.lean#L56) at the reference shows that raising the recovered \(1+1\) to a natural power gives that diagonal entry exactly for power three.

For an exact table the unit and the rescaling that preserves every output are unique. For every solution there is also an [opposite unit](SymmetryTrackEntry.lean#L46) on the same incidence graph. It produces another solution with a different table and exactly the same input symmetries. A coherent symmetry carries all the readings between the tables. The result fixes a unit inside a marked solution. Selecting an absolute physical length would require further argument.

In the coordinates constructed from the comparison table, write \(h(x,y)=x_1y_1^*+x_2y_2^*\). On triples \((t,x),(s,y)\) the forms are \(P=ts^*+h(x,y)\) and \(N=ts^*-h(x,y)\). The [adjoint identities](SymmetryTrackOperators.lean#L58) depend on the form. The two sides refer to the CP² and CH² sign conventions.

| Operator | Positive form \(P\), compact side | Indefinite form \(N\), hyperbolic side |
|---|---|---|
| Boost \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| Compact generator \(C_w(t,x)=(-h(x,w),tw)\) | Skew-adjoint | Self-adjoint |

Each generator is skew-adjoint for its own form. For a nonzero direction the proof gives a concrete failure of self-adjointness there. Both squares are self-adjoint for their respective forms. One phase \(i\), with \(i^*=-i\) and \(i^2=-1\), works in every direction. In particular,

\[
 C_{iv} B_w=B_v C_{iw},\qquad C_{iv}C_{iw}=-B_v B_w .
\]

The second law gives opposite squares for \(v=w\). These are equalities of readings in the recovered scalar codes. The result concerns the recovered Hermitian forms. Identifying the completed scalar field with the usual complex numbers and proving an unrestricted classification of geometries are separate questions.

## How the constraints interact

[Consistency](SymmetryTrackOperators.lean#L36) proves that if a returned chart exists, the paired motion repeat test at its mark is equivalent to the full criterion somewhere on the same graph. In the [recovered table](SymmetryTrackOperators.lean#L46), this is equivalent to the product law in all directions together with the temperature response at every point. A compatible direction map must act by the phase or its negative, with a single sign across all directions.

Both [counterexamples](SymmetryTrackExamples.lean) satisfy the geometric tests, including two-step return at every live point. The first satisfies all four adjoint identities and the response test but admits no compatible direction map. The second satisfies the product law and the strict decay criterion but fails the response test at the reference point. Thus even exact alternation and the adjoint signs leave a genuine selection question. The response here is the algebraic condition in the Lean statement. No claim about a cosmological cycle follows from it alone.

## Recovery and foundations

[Recording](SymmetryTrackEntry.lean#L66) places the three input tests, the recovery equivalence, the two-step law, the conclusion about the table, its measurements and the decoding rule into the resulting table at every finite depth. Conversely one can extract the tests from those records. A record of a conditional statement still retains its hypotheses. Reading a proposition from a record requires proof of the record.

[Replay log](track-replay.log) · [Dependency signatures](track-audit.json) · [Combined source](track-input.txt)

* All 80 new theorems and 13 definitions print empty axiom lists. Excluding the three model theorems, the general results use 4,937 declarations including 3,723 proofs. This part has no dependency on the constructed field models.
* The main replay has no Mathlib or Drk dependencies, no declared axioms, no opaque constants or quotient primitives, and none of the [37 excluded modules](forbidden.txt), which include the four-family search.
* Lean 4.29.1 checked 14,864 submitted declarations including 10,988 proofs and 253 further generated recursors, for 15,117 checks at trust level zero. The deliberately corrupted proof was rejected. Each of the three recording checks covered all 10,988 theorem declarations while retaining the hypotheses.
* Elaboration uses the compiled dependencies. The replay submits the collected declarations to a fresh kernel environment with zero imports. Lean's type theory and checking rules remain the foundation of this verification. This does not derive those rules from the table.

## Historical obligations

[Historical ledger](track-history.json) · [Arithmetic supplement](scalars/README.md) · [Equality supplement](rules/README.md)

**4,908 of 7,343** historical names retain or recover proofs with their original statements, including conditional statements and generated helpers. Of the 2,435 still open, 2,271 have dependencies in their original types, 162 are proposition equalities and two are search statements. The following reductions do not count as unconditional proofs of those statements.

* The arithmetic supplement proves 38 more supporting obligations, reaching 253 of 470. Its [joint reduction](scalars/Four.lean#L28) uses two historical premises for 19 more supporting statements and all eight outstanding arithmetic statements with cleared types, at the indicated universe levels. The premises concern unary maps on quotients and the strict order of Cauchy sequences. Two multiset equalities remain separately open.
* The equality supplement retains [eight historical schemes](rules/Telescope.lean#L195), three literal equalities, four test families and two table conditions at the stated universe instances. Identifying propositions from a shared double-negated bit is [equivalent](rules/Reflection.lean#L15) to propositional extensionality and excluded middle together. The needed reflection step remains open.
* These separate historical replays use computational declarations from Mathlib and Drk. The scalar supplement uses primitive quotients. Neither feeds the main geometric argument.

## Verification

The portable integrity check uses the Python standard library to reconstruct the combined input, compare the recorded results, verify both supplements and check the file hashes.

```sh
python3 -B check_track.py
```

For a fresh Lean replay use the original compiled verification workspace, [runner](lean.sh) and [module search paths](lean_path.txt). The archive includes the pinned predecessor and the replay evidence. The installed toolchain and compiled workspace are external.

```sh
ulimit -s 65520
python3 -B replay_track.py
python3 -B scalars/replay_scalars.py
python3 -B rules/replay_rules.py
```
