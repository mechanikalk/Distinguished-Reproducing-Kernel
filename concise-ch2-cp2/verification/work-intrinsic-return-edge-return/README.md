# Return from two observed contacts and eventual gain

[Entry point](ReturnEdgeDatum.lean#L86) · [Formal premises](edge-premises.md) · [Growth theorem](ReturnEdgeGrowth.lean#L98) · [Limits](ReturnEdgeExamples.lean#L51) · [All statements](edge-inventory.md) · [Definitions](edge-inputs.md)

## What is proved

For a binary relation \(Q\) on a type of labels, the [equivalence](ReturnEdgeDatum.lean#L84) and [solution theorem](ReturnEdgeDatum.lean#L86) give

\[
 \mathrm{er\_datum}(Q)
 \ \Longleftrightarrow\ \mathrm{pj\_datum}(Q)
 \ \Longleftrightarrow\ \exists e,K,\ \mathrm{rf\_solution}(Q,e,K,\mathrm{cs\_face\_other}(K)).
\]

[At an admitted unit](ReturnEdgeDatum.lean#L89) both tables agree entry by entry with the compact and reciprocal formulas. Either face gives back the test at the same unit. The [mark theorem](ReturnEdgeRecord.lean#L65) recovers a unique origin, one orbit of admissible references and a unique column action up to indistinguishable rows. Different initial incidences can have different solutions.

This presentation replaces several geometric requirements with a local comparison experiment and eventual gain. It defines the same class of incidences as the earlier projective criterion. No scalar field, numerical unit, dimension parameter, arithmetic operations, sign choice, cubic, completion, family list or temperature function occurs in the input.

## What the datum asks for

The [input](ReturnEdgeDatum.lean#L49) quantifies over labels \(e,o\), a column motion \(D\) and a displacement \(M\). They are relations on the original labels. Write \(P(x,y)\) when some \(t\) has \(D(y,t)\) and \(Q(x,t)\).

1. Both \(Q\) and \(P\) are symmetric. The same line motion \(D\) on both arguments preserves \(Q\). A line motion is total, onto and preserves alignment with every direction. The following conditions use \(P\).
2. The displacement is total and onto. It takes \(o\) to \(e\) and preserves and reflects agreement on each live line of probes. For each step from \(x\) to \(y\), either \(x\) meets \(e\) or \(y\) meets the reference axis. This is the earlier displacement condition with the transverse contact removed.
3. Turns fixing \(o\) can carry any point onto the reference direction. They preserve all comparisons obtained using paired line motions. The two legs of a pair preserve incidence together.
4. Each pair of radial targets other than \(o\) passes the [contact experiment](ReturnEdgeContact.lean#L51) below.
5. From each starting label on the reference axis one can [eventually gain an incidence](ReturnEdgeGrowth.lean#L49). Some reachable \(y\) meets a column \(k\) the starting label did not meet. Reachability is expressed by closure under the displacement. The input specifies neither a deadline nor the column.

Radial means equality or absence of a common neighbour. Alignment allows another name for a radial row. A live point is one whose row cannot be empty. All of these notions are defined using incidence. The [expanded input](edge-premises.md) includes the exact quantifiers.

## The contact experiment

Fix radial labels \(a,b\) other than the marked exception \(o\). Choose a paired motion taking \(e\) to \(b\) on one leg and \(k\) to \(j\) on the other. Simultaneously run a second paired motion from \(e\) and \(b\), using its first leg on both labels. The endpoints are \(u,v\). The duration is any positive number of steps, and all choices can depend on \(a,b\).

At the same time form successive sets of possible perpendicular endpoints. The first consists of the points that meet no probe on the reference axis. Each next set is the union of the points missing the directions of the live members of the preceding set. Let \(S\) be the set reached when the motion stops. The test is

\[
 u\in S,\qquad P(u,k),\qquad
 \forall z\in S,\ P(z,k)\Rightarrow z=a,\qquad P(v,j).
\]

Only one column needs a unique answer in that set. At the transported column a positive incidence suffices. This still requires a coupled run and uniqueness of the observed label on the first column. It is a substantive condition on the original relationships.

## Why the tests combine

* The last step reaching the reference produces a live direction missing it. This helps [identify the empty row](ReturnEdgeOrigin.lean#L147) before the transverse contact has been recovered.
* The single experiment \(a=b=e\) gives one column that singles out \(e\) in one returning set. [One column suffices](ReturnEdgeSingle.lean#L89). If another possible direction reaches that column, uniqueness identifies the direction. If it misses the column, the displacement carries its point to a hit there. Parallelism then forces the original point to have the empty row. [Propagation by turns](ReturnEdgeUnify.lean#L53) gives the two-step directional restriction.
* [The stationary-point alternative](ReturnEdgeFlow.lean#L73) applies to the actual displacement. Eventual gain prevents a stationary radial input. Therefore the original displacement must have a transverse contact. [Its identity is preserved](ReturnEdgeDatum.lean#L66) throughout the reconstruction.
* The possible endpoints alternate between the perpendicular and reference directions. A successful live return [factors into two steps](ReturnEdgeUnify.lean#L75). A positive hit at the transported column [determines its output](ReturnEdgeRecover.lean#L51). The [joint theorem](ReturnEdgeRecord.lean#L51) recovers simultaneous readings in every frame, persistence, the original support motion, the two fixed-direction bounds and the complete column test. The input requires none of these conclusions separately.

## Expansion and its limits

The [history theorem](ReturnEdgeGrowth.lean#L98) applies to every starting point, including those off the reference axis. For the input above it concerns the incidence \(P\) recovered as the links of the compact face. When \(D\) moves columns, \(P\) can differ from the initial \(Q\). Each step retains the previous rows and their observed comparisons and adds exactly one new incidence row, allowing multiple names for a row. For every time \(n\) some \(i\) equal to \(n+1\) or \(n+2\) has a positive comparison with a radial probe \(t\) that occurs at precisely time \(i\) along the whole path. The probe is available in the ambient geometry. The theorem makes no assertion that \(t\) is already a member of the finite history.

Two independent obstructions are checked.

* [Monitoring only the origin](ReturnEdgeFreeze.lean#L68) permits a different calibration on the same line. All the contact tests still hold and the history from the origin grows forever, while another radial starting point is stationary. No displacement gives the full return law at that recalibrated reference.
* [The converse test](ReturnEdgeExamples.lean#L51) gives a closed example with the other process conditions, eventual gain at every radial start, ordinary finite expansion, a unique uniform unit and all the tested \(3/2\) temperature responses. The contact experiment fails. Deriving it from those conditions alone would contradict the example.

[An admissible example fails the joint completion criterion](ReturnEdgeExamples.lean#L67) even with unbounded unit marks. [Two admissible incidences](ReturnEdgeExamples.lean#L74) disagree on whether the reciprocal face attains twice the unit on two interior arguments. The complete analytic CH² and CP² spaces have yet to be selected. The theorem about gain is an incidence result. It gives no cosmological time or energy scale.


## Verification

The [replay](edge-replay.log) checks 96 theorems and 16 definitions in 22 modules. All 112 local axiom lists are empty. The [audit](edge-audit.json) distinguishes the 34 declarations reached by expanding the input from the 6,954 declarations used by the general proofs. Six of the 16 new definitions occur in the input. Its dependencies include Lean logic and equality. The general proofs also use natural numbers, for instance to count the steps of a history.

Including the closed examples, 10,135 submitted declarations with 7,742 proofs and 105 additional generated recursors give 10,240 declarations checked at trust level zero in a fresh environment with no imports. The kernel rejected a corrupted proof. Two runs, including a fresh temporary directory with no local object files, produced byte-identical input, audit and log files. Elaboration uses the pinned Lean 4.29.1 and earlier modules. No Mathlib, quotient primitives, proof holes, opaque declarations, classical choice or propositional extensionality occur in the checked closure.

The [recording theorem](ReturnEdgeRecord.lean#L70) records the recovery equivalences and the fresh comparison bound on both faces. The replay also checks recording at every finite depth for all 7,742 proofs under `WholeComparison`. This records proved propositions with their original hypotheses. It does not discharge the hypotheses or justify the inference rules of Lean's type theory.

The [historical ledger](edge-history.json) retains 4,908 of 7,343 entries with 2,435 outstanding. The historical expression comparison uses its earlier environment and is separate from this dependency check. This package does not certify the entire original tree.

For the offline inventory and archive check, run

```sh
python3 -B check_edge.py
```

For fresh elaboration and kernel replay in this workspace with the compiled predecessors in the Lean path, run

```sh
ulimit -s 65520
python3 -B replay_edge.py
```
