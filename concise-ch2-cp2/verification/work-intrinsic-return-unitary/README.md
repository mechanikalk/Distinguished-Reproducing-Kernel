# One column comparison and products of simultaneous symmetries

[Input](ReturnUnitDatum.lean#L40) · [Full recovery](ReturnUnitTower.lean#L39) · [Symmetry result](ReturnUnitActions.lean#L39) · [Statement inventory](unit-inventory.md) · [Dependency scopes](unit-scopes.md) · [Kernel log](unit-replay.log)

Lean proves the equivalence

\[
 \mathrm{uc\_datum}(Q)\quad\longleftrightarrow\quad
 \mathrm{mt\_datum}(Q)\quad\longleftrightarrow\quad
 \exists e,K,\;\mathrm{rf\_solution}(Q,e,K,\mathrm{cs\_face\_other}(K)).
\]

The [marked result](ReturnUnitDatum.lean#L50) keeps the original relation, both marks, column motion and displacement. The new presentation changes which observations one must supply to get the solution. It accepts exactly the same incidences as the earlier input.

| Earlier requirement | Sufficient observations here |
|---|---|
| The column motion preserves and reflects every comparison. | A direction-preserving total and onto motion, a unique output row for each input, and **one** surviving positive comparison. The other base conditions also enter the proof. |
| Every simultaneous line symmetry passes all radial return trials on the column-adjusted relation. | For **each pair** of simultaneous line symmetries of the original relation, two orders of their repeated product have a common positive comparison at some start. No target or walk is prescribed for these tests. |
| A selected transverse symmetry passes the radial trials. | Retained. This supplies a walk, an isolated positive comparison and a product comparison for each nonexceptional radial target. |

## The input on one binary relation

Take symmetric incidence \(Q\) on labels \(X\). A simultaneous line motion is total and onto, preserves all direction memberships, and preserves and reflects \(Q\) when applied in both slots. Repeated names of the same row are permitted. For each pair \(H,J\) of these motions require a starting label such that the paths

\[
 H,J,H,J\qquad\text{and}\qquad H,H,J,J
\]

can finish at labels that both meet some column of \(Q\). The start and column may depend on the pair. This is the only product test made on the original incidence. It uses no marks, unit or choice of polarity.

There must also exist marks \(e,o\), a column motion \(D\) as in the first row of the table, and a displacement \(M\). Set \(P(x,y)\) to mean that some \(D\)-image of \(y\) meets \(x\) in \(Q\). The [base on P](ReturnUnitBase.lean#L38) requires symmetry, a displacement taking \(o\) to \(e\) with the parallel comparison and contact conditions, absence of fixed points on the reference direction, alignment by incidence symmetries, and the transverse trials. The displacement and the column motion have different roles.

The expansion still uses 18 project definitions and two structures. The definitions for the input and base replace two previous names. The intermediate `uc_process` does not enter the input. [Full expansion](unit-scopes.md) lists the terms, including iteration through predicates. Neither the field, the arithmetic operations, the cubic formula, nor a classification of geometric families appears in this expansion.

## Why the reduced observations suffice

1. **One contact forces full column preservation.** The well-defined action on rows and symmetry of both incidences pair the column motion with its reverse on \(P\). From the surviving contact their outputs agree at one live row. [Rigidity](ReturnUnitLocal.lean#L85) propagates agreement to every row. This argument uses the base and does not use the simultaneous product test.
2. **The chart comes first.** The [separated chart](ReturnUnitChart.lean#L81) and [square roots](ReturnUnitChart.lean#L66) follow from the base. Scalar multiplication may still depend on order at this stage. On the separated chart the column motion squares to the identity and acts at the reference by a scalar satisfying \(a^2=1\). [Cancellation](ReturnUnitSign.lean#L37) gives either sign. Both commute with all scalars. Consequently [the simultaneous line motions are the same](ReturnUnitCentral.lean#L68) for \(P\) and \(Q\), before the product test.
3. **A single comparison for each pair forces commutation.** Transport the tests to \(P\). The common incidence fixes the two orders on one live row, hence on all rows. On the chart this gives pairwise commutation of the unitary scalars. [Two applications of the Cayley transform](ReturnUnitSkew.lean#L37) give commutation of the skew-adjoint scalars.
4. **Square roots and anisotropy handle mixed products.** The argument below gives [full scalar commutation](ReturnUnitMixed.lean#L60). The [two orders](ReturnUnitProcess.lean#L76) agree at the reference and hence on every row, [even for two arbitrary paired motions](ReturnUnitRestore.lean#L37). At each nonexceptional target, keep the walk, layer and isolating column used by the transverse motion. This [single choice for the target](ReturnUnitRestore.lean#L48) works for **all simultaneous line motions at once**. It [restores every earlier trial](ReturnUnitRestore.lean#L65) without a separate choice of walk for each symmetry.

### The mixed commutation argument

In the following equations letters denote readings on the recovered reference axis. The Lean proofs use relational multiplication and addition, with all intermediate witnesses constructed.

Let \(a^*=a\) and \(i^*=-i\). Since \(ai+ia\) is skew, it commutes with \(i\). Cancelling the middle term gives \((ai)i=i(ia)\). Thus the [commutator](ReturnUnitBracket.lean#L63) \(t=ai-ia\) is self-adjoint and satisfies \(ti+it=0\).

For nonzero \(i\), take \(r^2=t\). Then \((r^*)^2=t\), and \(k=r-r^*\) commutes with \(t\). Both \(k\) and \(kt\) are skew, so both commute with \(i\). If \(k\) is nonzero, cancellation forces \(t\) to commute with \(i\) and hence vanish. In the [remaining case](ReturnUnitRoot.lean#L41) the root is self-adjoint. Applying the first calculation to \(r\) gives

\[
 (ri)^*(ri)+(ir)^*(ir)=i^*(ti+it)=0 .
\]

[Geometric anisotropy](ReturnUnitAniso.lean#L37) forces both products to vanish. [Cancelling](ReturnUnitVanish.lean#L41) the nonzero factor gives \(r=0\). Thus \(t=0\) in both cases. The case \(i=0\) is immediate. The proof uses no distinguished imaginary unit, polar factorization or scalar commutativity premise.

On any separated chart obtained from this base, the surviving opposite-order edge test is [equivalent to skew commutation](ReturnUnitRestore.lean#L114) and [equivalent to full commutation](ReturnUnitRestore.lean#L98). The [edge version](ReturnUnitRestore.lean#L88) of the product test already appeared in the earlier residual work. Here it follows from the repeated product observation, and the argument works with the transverse trials and roots in place of a polar decomposition.

## Which symmetries belong to the common object?

For a solution with reference \(e\), let \(K,L\) be its two tables. A bridge is a total, onto correspondence preserving and reflecting the indicated binary relation. The [same bridges](ReturnUnitActions.lean#L39) preserve the original incidence, the links of \(K\), and the links of \(L\). When the correspondence is a bijection these are exactly the same incidence automorphisms.

For any total and onto correspondence \(H\), [the criterion for the three-place tables](ReturnUnitActions.lean#L57) is

\[
 \mathrm{carry}_H(K,K)\;\longleftrightarrow\;
 \bigl(\mathrm{Bridge}(Q,Q,H)\land H(e,e)\bigr)
 \;\longleftrightarrow\;\mathrm{carry}_H(L,L).
\]

Thus both tables pick the same stabilizer of the reference. Among simultaneous **line** motions, [this is precisely trivial action on rows](ReturnUnitActions.lean#L84). The restriction to line motions matters. A general incidence symmetry fixing the reference may move other rows.

## What the tower returns

The [entry theorem](ReturnUnitTower.lean#L39) has just the new datum as its mathematical premise. It returns a unique origin, both tables on the original labels, agreement of the quadrance and spread readings, the new datum on both sets of links, and a chart with repeated rows identified. The chart supplies the geometric operations, two-sided inverses for nonzero scalars, square roots on the reference axis, a unique uniform unit, an axial phase, point logic and the response at index \(3/2\). The [solution equation](ReturnUnitDatum.lean#L81) fixes the two cubic formulas for a given original incidence and reference.

[Recording](ReturnUnitRecord.lean#L40) includes the new input on both links, the symmetry criterion and the reduction. At any fixed finite depths, [every solution records a claim](ReturnUnitTower.lean#L79) precisely when the claim follows from the input. Some solution over a given relation records the claim precisely when that relation satisfies the datum and the claim holds. The conditional proofs keep their hypotheses.

[Existence](ReturnUnitRecord.lean#L65) is closed using a constructed model. A [joint completion test can still fail](ReturnUnitRecord.lean#L76) and [two admitted models disagree](ReturnUnitRecord.lean#L84) on an interior reading at twice the unit. The work leaves analytic CH²/CP² selection open. The remaining motion and contact conditions, the transverse trial and the product test still require justification from any more primitive proposal for reproduction. No independence result for these requirements is asserted.

## Verification

The 18 new source modules contain 62 theorems and three definitions, all with empty axiom lists. They compiled separately. The two checks below start the Lean 4.29.1 kernel at trust level zero with no imports and reject a corrupted proof.

* The [independent reduction replay](reduction-replay.log) checks just the proof of equivalence at fixed witnesses and its existential version. It submits 1,144 declarations including 883 proofs and generates 24 recursors. Its [declaration list](reduction-names.json) matches the dependency closure of those statements in the larger replay. The reduction uses incidence arithmetic but no `Nat`, `Bool`, `Start`, cubic formula or solution predicate.
* The [combined replay](unit-replay.log) checks 10,447 submitted declarations including 8,019 proofs and generates 105 recursors for 10,552 declarations in all. The recovery theorem alone reaches 7,092 declarations including 5,513 proofs. The full check verifies recording of all 8,019 proofs at every finite depth under `WholeComparison`. The broader recovery uses natural numbers and Booleans.

Both checks use predecessor modules to elaborate source before replay. The source imports include old family-search modules. Their declarations are excluded from the actual dependency graphs. Neither source imports nor proof graphs contain Mathlib. The proof graphs exclude axiom declarations, holes and quotient primitives. Lean type formation, inference and inductive reasoning remain foundational.

The separate [historical ledger](prior/coherence-history.json) retains 4,908 of 7,343 names. Of the 2,435 outstanding names, 2,271 concern historical types under review, 162 concern literal equality of propositions and two concern extracting proof-search successes. This package adds no historical credit.

Run `python3 -B check_unit.py` to verify the stored inputs, direct dependencies, scopes, inventories, prior hashes and manifest offline. In the workspace, `python3 -B check_unit.py --history` additionally checks all 42 predecessor report hashes. To repeat the kernel checks using the pinned Lean installation and local predecessor modules, run

```sh
ulimit -s 65520
python3 -B replay_reduction.py
python3 -B replay_unit.py
```

The archive includes the two audit inputs, logs, dependency lists and checkers. Fresh elaboration requires the local installation and predecessor objects on the supplied path.
