# One target, a product comparison and the negative unit

[Formal input](ReturnCoTest.lean#L37) · [Main theorem](ReturnCoDatum.lean#L51) · [Premise inventory](coherence-premises.md) · [All new statements](coherence-inventory.md) · [Definitions](coherence-inputs.md)

## Main result

For a binary incidence relation \(Q\), Lean proves

\[
\mathrm{co\_datum}(Q)\ \longleftrightarrow\ \mathrm{er\_datum}(Q)
\ \longleftrightarrow\ \mathrm{pj\_datum}(Q)
\ \longleftrightarrow\ \exists e,K,\ \mathrm{rf\_solution}(Q,e,K,\mathrm{cs\_face\_other}(K)).
\]

The [marked theorem](ReturnCoDatum.lean#L42) keeps both marks, the original column action and the original displacement. The [equation](ReturnCoDatum.lean#L54) identifies both faces entry by entry at an admissible unit. The new formulation changes how the conditions can be tested. It selects exactly the same class of relations as its predecessor.

[One earlier hypothesis](ReturnCoRecover.lean#L62) asked for a common trajectory experiment on two radial targets, with a second positive reading at a transported column. The new input tests one target at a time. It also replaces the prior demand for turns preserving every paired probe by unrestricted incidence alignment and a product observation on just one transverse turn and the simultaneous line motions. The new observation still constrains two motions together.

## What the input requires

The [outer test](ReturnCoDatum.lean#L35) asks that \(Q\) be symmetric, that \(D\) be a simultaneous line motion, and that the process below hold for
\(P(x,y)\iff\exists t,\ D(y,t)\land Q(x,t)\).
Here \(e,o,D,M\) are quantified witnesses. All conditions below refer to \(P\), which can differ from \(Q\) before choosing the compact face.

* The process incidence is symmetric. The displacement \(M\) is total and onto, maps \(o\) to \(e\), and preserves and reflects agreement on every live line of probes. At each step either the old point meets \(e\) or the new one meets the reference axis. From each point on that axis there is a reachable point meeting some column the starting point missed.
* Every radial direction intersects the reference axis somewhere. This replaces the earlier fixed-point condition on the selected turns. The intersection need not be marked or unique. Radial means equality or absence of a common neighbour. Alignment permits another name for a radial row.
* Each point can be taken to the reference direction by an incidence bridge, a total and onto relation preserving and reflecting incidence. One such bridge takes a point missing every probe on the reference axis to \(e\) and passes the trials below. Every simultaneous line motion must also pass them. A line motion preserves alignment with each direction. A pair of line motions respects incidence jointly. A simultaneous line motion uses the same motion on both legs.
* For each tested symmetry \(U\) and each radial \(a\), either \(a=o\) or one can find a paired motion \(H,J\), a positive walk of \(H\) from \(e\) to \(a\), and a column \(k\) meeting \(a\) alone among the points of the corresponding perpendicular layer. The first layer consists of points missing every probe on the reference axis. Every next layer consists of points missing the directions of some live members of the previous one. The walk and the layer advance together.
* For this chosen \(H\), two ways of repeating a composite must share one positive comparison. Starting at some \(x\), the paths
  \[
  U,H,U,H \qquad\text{and}\qquad U,U,H,H
  \]
  end at points meeting one common column. The input specifies neither the starting point nor the column. They need not be \(e\) or \(k\). The witnesses, walk length and paired motion may all depend on \(U,a\).

There is no scalar type, phase, square-root operation, cubic formula, dimension parameter, thermal response or family list in this input. The geometric content is substantial. In particular a common incidence of those two paths is stronger than the statement that each path preserves incidence separately.

## What the joint proof recovers

1. [Axis intersections](ReturnCoAxis.lean#L44) force \(o\) to be the unique label aligned with every point. [Every incidence bridge fixes it](ReturnCoAxis.lean#L68). The [empty row](ReturnCoOrigin.lean#L117) is derived before the general probe-preservation law.
2. [Cancellation of the two outside actions](ReturnCoProduct.lean) identifies the common comparison with a single crossed incidence. Agreement of paired actions at one live point propagates to all rows. [Iteration and the choice of one walk per target](ReturnCoRigid.lean#L78) extend the test to all paired motions. For the selected transverse turn this forces preservation of all their probe tables.
3. The [reference contact](ReturnCoRank.lean#L143) bounds the returning directions. [Eventual gain](ReturnCoChart.lean#L47) rules out a stationary radial start. The resulting [chart](ReturnCoPlane.lean#L37) separates repeated rows. The [factorization](ReturnCoChart.lean#L92) gives two equal steps at every live radial target.
4. A simultaneous motion supplies the action of a unitary scalar. Its compatibility with the paired motions suffices to [derive commutation of all scalar products](ReturnCoAlgebra.lean#L51). The Cayley transform controls the skew-adjoint part. The trace is central because self-adjoint and skew-adjoint terms commute. Recombining the two parts and cancelling the doubling gives full commutativity.
5. [The original two-target experiment follows](ReturnCoRecover.lean#L62). The [global product theorem](ReturnCoRecord.lean#L58) gives identical incidence rows at every input even for two arbitrary paired actions on their first legs. This is agreement of comparisons. It allows distinct labels for the same row.

## A sharper test once a chart is available

In this section the hypotheses matter. On a chart satisfying `Start`, remove the product observation from the trial and call the remaining single-target condition \(T(a)\). This includes the exceptional target \(o\). For every radial \(a\) the [pointwise equivalence](ReturnCoTarget.lean#L41) is

\[
T(a)\ \longleftrightarrow\ \exists t,\ \mathrm{Times}(t,t,a).
\]

On a returned table \(K\) satisfying `ReturnsAt K e f o`, set \(Q=\mathrm{Links}(K)\) and take \(a\) with \(\mathrm{Plus}(e,a,o)\), the additive opposite of the unit. The [balance theorem](ReturnCoTarget.lean#L82) gives

\[
 (\exists M,\ \mathrm{co\_process}(Q,e,o,M))
 \ \longleftrightarrow\
 T(-e)\ \land
 (\forall x,\ \exists w,\ \mathrm{Response}(K,e,f,x,3,2,w)).
\]

[The negative-unit test](ReturnCoTarget.lean#L73) is equivalent to the four-step cycle on this table. It [supplies a skew-adjoint phase](ReturnCoThermal.lean#L59). The response at \(3/2\) can be replaced by [one permitted odd-over-even response per point](ReturnCoThermal.lean#L51) or [responses arbitrarily near the specified ceiling](ReturnCoThermal.lean#L42). The equivalence also identifies the [previous closure condition](ReturnCoThermal.lean#L35). These are chart-level results. The input on the original relation mentions neither the negative unit nor temperature.

[Two closed examples](ReturnCoExamples.lean#L37) separate the requirements constructively. Both have expansion, a unique uniform unit, eventual gain on the reference line and the product observation for all simultaneous line motions against all paired line motions.

| Returned chart | Trial at the negative unit | Thermal response |
|---|---|---|
| Real model | Impossible | Available at \(3/2\) for every point |
| [Model with a skew-adjoint phase](ReturnCoExamples.lean#L58) | Successful | Fails at the unit for every odd-over-even index, despite the decay threshold and all tested integer responses |

Neither chart admits the process at the displayed marks. The [other examples](ReturnCoExamples.lean#L82) still show that even a successful input can fail the joint completion criterion and that two admissible incidences can disagree at the doubled unit. The results leave analytic CH²/CP² selection open.

## Verification and limits

The [replay log](coherence-replay.log) reports 91 new theorems and nine definitions in 17 modules. All 100 have empty axiom lists. Each module also compiled separately. The [audit](coherence-audit.json) reports 37 declarations in the transitive expansion of the input, including logic, constructors and two relational structures. The preceding input reached 34. Six local definitions enter this new input. The purpose of the change is to reduce the observations required and isolate their consequences. Counting names alone would miss that distinction.

The local product and probe proofs reach 157 declarations. The general results reach 7,082 and exclude the concrete field models. The four closed examples are checked separately from the abstract scope. The [recording theorem](ReturnCoRecord.lean#L74) recovers the datum on both faces and records the equivalence and growth results. The [thermal recording theorem](ReturnCoThermal.lean#L65) covers the joint balance and phase implications.

Including the examples, the fresh Lean 4.29.1 kernel checked 10,237 submitted declarations, including 7,826 proofs, plus 105 generated recursors at trust level zero with no imports. It rejected a corrupted proof. A repeat in an independent directory without local object files reproduced the combined input, audit and log byte for byte. Source elaboration uses predecessor modules on the pinned local Lean path. The replay of the resulting dependency closure starts fresh. The checked closure has no Mathlib, external axioms, proof holes, choice, propositional extensionality or quotient primitives. It uses Lean logic, equality, inductive types and, in larger proofs, natural numbers for iteration.

The replay checks recording at every finite depth for 7,826 proofs under `WholeComparison`. Recording preserves the hypotheses of each proposition. It cannot turn an implication into a proof of its premise. Lean's inference rules remain part of the foundation.

The [historical ledger](coherence-history.json) retains the previous classification of 4,908 out of 7,343 statements, leaving 2,435 outstanding. This new proof package has no new historical credits. The ledger concerns the older tree and is distinct from the kernel count above.

To verify the archive inventories and the predecessor package offline, run

```sh
python3 -B check_coherence.py
```

For fresh elaboration and kernel replay in this workspace with the compiled predecessors, run

```sh
ulimit -s 65520
python3 -B replay_coherence.py
```
