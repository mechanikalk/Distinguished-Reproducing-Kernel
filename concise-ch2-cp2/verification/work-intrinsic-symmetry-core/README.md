# One return for directions and motions

[Criterion](SymmetryCoreRecover.lean#L63) · [Conclusions](SymmetryCoreEntry.lean#L37) · [Closed witness](SymmetryCoreEntry.lean#L59) · [Expanded inputs](core-basis.md) · [New declarations](core-inventory.md)

## The selection step

Let \(Q\) be a binary incidence relation. Follow all possible perpendicular directions while repeating an incidence motion. Ask for a time when the original direction has returned and **at that same time** every radial target can be reached consistently in every incidence frame. The length is unspecified and common to all targets. Different targets can use different motions.

The [joint return](SymmetryCoreRun.lean#L50) forces a solution with a **two-step return**. It also forces commutative scalar multiplication and square roots for all radial scalars. The proof recovers the earlier compact comparison law in both directions. The scope is the class of relations satisfying the [ambient conditions](SymmetryCoreBase.lean#L46) below. There is no appeal to a list of geometric families.

| Requirement under the same ambient conditions | Exact result |
|---|---|
| [Two independent return times](SymmetryCoreSeparate.lean#L93) | A chart satisfying the previous Start criterion |
| [One common return time](SymmetryCoreRecover.lean#L55) | A Start chart with the previous repeat law |
| [One common return on a chart](SymmetryCoreRecover.lean#L87) | Compatible products in all directions and temperature response at all points |

The [first countermodel](SymmetryCoreExamples.lean#L37) passes both independent tests, all four adjoint identities and the response at all points. It has no product-compatible direction map. The [second](SymmetryCoreExamples.lean#L59) passes both independent tests and the product law. It has strict decay but fails the response test at the reference. In each example **no choice of marks** can give the common return. This isolates the effect of requiring the two times to agree.

## The binary formulation

The only free inputs of **sc_datum** are a type and a relation. The reference \(e\) and origin \(o\) are existentially quantified. The [full list](core-basis.md) expands every test.

* A silent point has no neighbors. Live means that silence leads to a contradiction. A point is radial to \(x\) if it equals \(x\) or has no common neighbor with \(x\). The direction of \(x\) allows all representatives of the rows of its radial points.
* A [pair](SymmetryCorePair.lean) consists of two total, onto relations that move points within their directions. Incidence \(Q(x,y)\) must agree with \(Q(u,v)\) whenever the first motion takes \(x\) to \(u\) and the second takes \(y\) to \(v\). A turn preserves incidence readings obtained by moving the second argument by the first half of any such pair.
* The ambient conditions require symmetry of \(Q\), thinness (equal rows give double-negated equality), a silent origin and a [displacement](SymmetryCoreShift.lean). The displacement is parallel, takes a neighbor of \(e\) to \(o\) and \(o\) to \(e\). At every point its step must be a parallel image of the step at the origin. A turn can bring each point onto the reference direction. For each point one must exhibit a contact on the radial set of \(e\) or exclude every such contact. This constructive alternative remains a condition.
* The previous requirement about preserving every quiet direction is [derived](SymmetryCoreShift.lean#L62) using [reciprocity](SymmetryCoreReciprocity.lean) and the incidence motions. The normalization contact still matters. The criterion uses no dilation family, scalar operations, perpendicular operator, phase or temperature as input.

## Why the common return yields squares

The [first layer](SymmetryCoreRun.lean#L39) contains all points with no contact in the radial set of \(e\). Each next layer collects the same test applied at all live points of the preceding layer. At each step the motion also advances by one composition. Lean expresses positive iteration through closure under this operation. The input uses no natural-number index. A returning layer contains \(e\) and every one of its endpoints must be aligned with \(e\).

For a radial target \(a\) other than the origin, the [motion rule](SymmetryCoreRun.lean#L45) requires a motion \(M\) whose iterate \(W(M)\) satisfies
\[
   U(a)=\operatorname{sat}\big(W(M)(U(e))\big)
\]
for the first half \(U\) of **every** incidence pair. The right side allows every name of a resulting row. The identity frame pins the target. Comparing the identity and the frame that reaches another scalar gives [commutative multiplication](SymmetryCoreProducts.lean#L61).

A returning layer supplies a live transverse point \(f\). The [induction](SymmetryCoreHalve.lean) alternates two possibilities. Either the layer contains \(f\) and one more composition gives a square, or it contains \(e\) and the current iterate already factors into two equal incidence motions. The first possibility is excluded at return because \(f\) cannot be aligned with \(e\). This is a factorization on every input of the motion. Using those factors gives the same target readings in two steps. The [converse](SymmetryCoreRecover.lean#L48) constructs a common two-step return.

## Which side is self-adjoint?

The recovered scalar codes define \(h(x,y)=x_1y_1^*+x_2y_2^*\). On triples \((t,x),(s,y)\), use \(P=ts^*+h(x,y)\) on the compact side and \(N=ts^*-h(x,y)\) on the hyperbolic side.

| Generator | CP² sign convention \(P\) | CH² sign convention \(N\) |
|---|---|---|
| \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| \(C_v(t,x)=(-h(x,v),tv)\) | Skew-adjoint | Self-adjoint |

[One phase](SymmetryCoreOperators.lean#L54) works in every direction. It satisfies \(i^*=-i\), \(i^2=-1\). Scalar multiplication by \(i\) is skew-adjoint for both forms, and \(C_{iv}=i B_v\). In particular \(C_{iv}C_{iw}=-B_vB_w\). These are equalities of readings on scalar codes. The [equivalent test](SymmetryCoreOperators.lean#L37) starts from two total relations satisfying signed adjoint tests against the three basis inputs, one trace of their compositions and the temperature responses. The arrows need no linearity premise.

## What returns with the table

[Both motion classes](SymmetryCoreSymmetry.lean#L76) are recovered exactly. A turn of \(Q\) is equivalent to a simultaneous symmetry of the reconstructed table. An incidence pair of \(Q\) is equivalent to a pair preserving every table output in both orders.

The [unit orbit](SymmetryCoreOperators.lean#L89) identifies all admissible reference choices. They have the same origin and lie on the orbit of the first reference under turns, with distinct names on the chosen radial set. The [closed example](SymmetryCoreEntry.lean#L59) has two distinct exact tables on one graph. No field, graph or existence hypothesis is supplied to this theorem.

The [duplicate-point example](SymmetryCoreDuplicate.lean#L71) preserves the complete common return, the other ambient tests and even a unique origin. A second name for one transverse point makes thinness fail. Dropping the condition on point names while keeping literal equality would change the class of solutions.

For any proposed table \(K\), [exact recovery](SymmetryCoreRecord.lean#L36) takes its own links \(Q\). The earlier law **cl_datum** holds precisely when the conditions hold at some marks and **Dual Q e true** agrees entry by entry with \(K\). The [recording theorem](SymmetryCoreRecord.lean#L58) proves the equivalent statement about membership of these conditions, the characterization itself and the rule for reading records at all finite depths. The reverse implication uses the three records for the ambient conditions, recurrence and agreement. It does not use the record of the conclusion.

The geometric derivation is conditional on the binary tests, with a closed witness for their consistency within Lean. It does not deduce the tests from preservation alone, identify an unrestricted unique CH²/CP² geometry, establish completeness of the usual complex field or select a physical length. Lean's type theory and checking rules remain in use.

## Verification and scope

[Kernel replay](core-replay.log) · [Dependency types](core-audit.json) · [Combined input](core-input.txt) · [Historical classification](core-history.json)

The input criterion expands to 19 definitions, the Parallel structure and its constructor, and 14 declarations of core logic. The earlier test also used a Dilation structure. These are counts of reachable names. The assumptions occur in the contents of the definitions.

* All 107 new theorems and 14 definitions give empty axiom lists. After setting aside the six model theorems, the general proofs depend on 4,937 declarations, including 3,729 proofs. Their dependency closure excludes the constructed field models.
* The main replay submitted 14,993 declarations including 11,092 proofs. Lean 4.29.1 checked these and 253 further generated recursors in a fresh kernel environment at trust level zero with zero imports. The corrupted proof was rejected. All three forms of proof recording covered the 11,092 proofs, retaining their hypotheses.
* The main dependency closure has no Mathlib, Drk, axiom declarations, primitive quotients or opaque constants. It avoids the [excluded modules](forbidden.txt), including the four-family search. Elaboration uses the existing compiled dependencies before fresh replay.

## The historical propositions

The historical count remains **4,908 of 7,343** with their original statements, including conditional theorems and generated helpers. Of the 2,435 still open, 2,271 have unresolved dependencies in their types, 162 ask for literal equality of propositions and two are search statements. The two supplements below are separate checks on the historical library. They do not contribute to the main proof.

* The [logical reduction](logic/README.md) proves that the historical rules imply excluded middle. Its [equivalence](logic/JointLogic.lean#L22) retains three unchanged historical schemes, explicit tests and the six auxiliary universe instances from the previous reduction. Those tests also need proofs. Propositional extensionality remains open.
* The [scalar work](support/README.md) recovers 50 more supporting library declarations with empty axiom lists, including 48 theorems. For nine earlier proof bodies the audit isolates a single remaining axiom dependency. Three depend on propositional extensionality and six on quotient soundness. These dependencies concern the current proofs. The [joint result](support/Residue.lean#L23) using both principles is conditional.
* The supplements use historical computational definitions from Mathlib and Drk. The scalar supplement uses primitive quotients. Neither supplement counted a conditional reduction as a proof of an open historical statement.

## Rechecking

The Python standard library suffices for the portable integrity check of the saved evidence, combined source, inventories and both supplements.

```sh
python3 -B check_core.py
```

For a fresh Lean run use the compiled verification workspace, [runner](lean.sh) and [module paths](lean_path.txt). The archive includes the pinned predecessor and replay evidence. The installed toolchain and compiled workspace are external.

```sh
ulimit -s 65520
python3 -B replay_core.py
python3 -B logic/replay_logic.py
python3 -B support/replay_support.py
```
