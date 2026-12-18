# Which premises are discharged?

[Equations (4) and (5)](Directions.lean) define a direction and agreement in that direction from one binary relation \(Q\). Together all directions recover equality of rows. These definitions apply to every relation. They do not by themselves require that any state reproduce itself.

**Existence is proved. Universal recovery from the short description is a separate claim.** The distinction is between constructing one solution and showing that every input which passes a particular test has to be a solution.

| Starting point | What follows | Proof |
| --- | --- | --- |
| One constructed instance | Both tables, exact recovery from either one, reproduction of comparisons and growth at every depth | [Closed theorem](RHRepeatClosure.lean#L78) |
| A symmetric relation, a mark \(e\) with \(Q(e,e)\), and the proposed comparison rule below | Every live point on the reference axis is reached by applying one motion twice | [Repeated motion](RHRepeatForce.lean#L56) |
| The same inputs and a blank row | A square root and its adjoint in the existing relational operations | [Scalar proof](RHRepeatScalar.lean#L22) |
| The same inputs with distinct names on the axis | The older single-axis condition, including its contact witness | [Axis proof](RHRepeatScalar.lean#L34) |
| Exact recovery of both tables from either one, with the same unit and exact preservation of entries | Insufficient to imply the comparison rule or the geometry | [Nine-point example](RHRepeatNine.lean#L97) |

## Reproducing a comparison before arithmetic

Here is a candidate law to test separately from the definitions of direction and agreement.

> Every live comparison with the unit can be reproduced by comparing the two readings of one detectable cell taken in opposite orders.

A [paired change](RHRepeatReading.lean#L15) moves both inputs, preserving every direction and all contacts. To [compare cells](RHRepeatReading.lean#L19), apply the same first component to their first inputs and ask whether their contact answers always agree. Write this agreement as \(M\).

For each \(a\) in the unit direction, the [proposed law](RHRepeatReading.lean#L25) gives either a blank row or a cell \((x,y)\) with readings \(u,v\) in that direction such that

\[
 M((x,y),(e,u)),\qquad M((y,x),(e,v)),\qquad M((e,a),(v,u)).
\]

Some paired test must give a positive contact on the reversed cell. This last clause excludes a reading that passes only because all the tests miss. None of these tests names a scalar operation.

The proof first recovers a paired change \(H,G\) with \(e\) sent to \(u\) by \(H\) and \(v\) sent to \(e\) by \(G\). Apply \(H\) to \(u\). [The last comparison](RHRepeatForce.lean#L22) supplies a contact shared by its image and \(a\). Since both lie on the same direction their rows agree. This yields the path \(e\to u\to a\) and [discharges the old closure condition on the axis](RHRepeatForce.lean#L64). The proof uses neither a geometric frame nor a field.

## Where the geometric input remains

At a self-contacting mark, the [exact criterion](RHRepeatClosure.lean#L67) is

\[
\begin{split}
 &\text{there are solution tables carrying all the conclusions below}\\
 &\qquad\Longleftrightarrow\quad
 \text{the comparison law holds and a compatible frame exists.}
\end{split}
\]

The frame is the existing `hs_frame_base` in `Witness.lean` in the base archive. It requires symmetry, a blank row, a perpendicular motion taking a transverse mark \(f\) to \(e\), and a slide along that frame taking the blank to \(e\). Each point must either meet the line through \(f\) or lie along \(e\). Every point contacting \(e\) must admit a contact symmetry placing it along \(e\). Self-contact supplies the level clause. All clauses must hold together for the same frame.

The [reverse implication for axis closure](RHRepeatSupply.lean#L40) uses the perpendicular motion and slide. Using that implication to justify the comparison law before deriving the frame would leave the frame as a premise. The criterion here concerns the existing solution predicate. Requiring literal equality of scalar names needs its own separation argument.

## What grows

There are two different places to test reproduction. The rule above sees the original contacts. The [test on emitted labels](RHRepeatTable.lean#L19) asks whether a comparison of any two outputs reappears on the opposite readings of a single cell, with the same reports on both faces. The [proof for solutions](RHRepeatNext.lean#L23) supplies this. No equivalence of these two tests on arbitrary inputs is assumed.

Start with the constant-row labels. At each step compare all pairs of previous labels. Take all opposite readings of cells which reproduce a comparison on both faces. [The iteration](RHRepeatTable.lean#L30) uses just the two tables. Its natural number indexes how many times the test has been applied.

For a solution the following facts hold simultaneously.

* [Either face can start](RHRepeatAgreement.lean#L38). The reached labels at every depth are the same as those obtained by taking successive square roots of the unit row on the self-contacting face.
* [Each previous comparison is reproduced](RHRepeatPartition.lean#L45) with both readings in the next stage. Allowing the two faces to report in independent orders [gives exactly the same stage](RHRepeatFree.lean#L23).
* [Each previous row has exactly two child rows](RHRepeatBranches.lean#L71) when compared with the unit. The [children exhaust the next stage](RHRepeatPartition.lean#L22), and different parents have disjoint children up to row equality. Thus the row counts start at one and double at each step. Lean proves the two-child partition directly.
* [The old labels remain and a genuinely new row appears](RHRepeatAgreement.lean#L62). It is emitted by both tables. In the earlier [proof from motions](RHRepeatGrowth.lean#L55) this step needs a direction outside the unit axis and a nontrivial interchange. The solution supplies both.

The ambient tables stay fixed. A witnessing cell may use points outside the previous stage. This proves growth of the accessible labels. Regeneration from each restricted table in isolation and growth of the underlying point space would be further claims.

## Why the distinction matters

In the [nine-point example](NINE.md) exact recovery from either table succeeds. The reachable labels progress from \(\{1\}\) to \(\{1,-1\}\) and [stay there](RHRepeatNine.lean#L59). In the first table the comparison of \(1\) with \(-1\) yields zero. Opposite readings always agree in this example. Reproducing that comparison would require a scalar \(u\) with \(1+u^2=0\) modulo three. [No such reading exists](RHRepeatNine.lean#L40). The [contact rule fails as well](RHRepeatNine.lean#L50).

Recording a proved implication in the solution preserves the implication with its hypotheses. The [positive record](RHRepeatClosure.lean#L52) and [nine-point record](RHRepeatNine.lean#L97) illustrate why membership alone cannot supply a missing premise.

## Verification

Run `python3 -B audit/check_repeat.py` here to rebuild as needed and replay the ten proof groups with one guarded Lean process at a time. Add `--inventory` to check the saved [premises and dependencies](verification/repeat/inventory.tsv) and [counts](verification/repeat/totals.json) without running Lean.

The 22 modules add 72 theorems and 12 definitions. The combined replay checks 6,746 declarations and records 5,125 theorem statements. The comparison-to-square group has 88 declarations and uses no natural numbers, geometric frame or prior constructed model. The example and the positive construction are checked independently. The replay starts from an empty environment at trust level zero, admits no axiom declarations, and rejects a deliberately corrupted existence proof. The check relies on Lean's type theory and kernel.
