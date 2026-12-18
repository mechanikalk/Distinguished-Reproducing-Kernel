# Recovering the two motions from the comparison table

The [normalized criterion](diagonal/RHDiagCriterion.lean#L21) contains no shift or turn. The [forward implication](diagonal/RHDiagInputs.lean#L22) proves the three statements in question. Every point has a unit displacement. Every point has a perpendicular output. Displacement preserves directional agreement. It also reflects agreement.

These results are conditional. The shorter principle $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ still needs a specification of evaluation that supplies the geometric conditions below. The archived Lean datum has not changed. Its [equivalence](diagonal/RHDiagCriterion.lean#L74) retains the presentation and naming conditions.

## What the proof uses

Write $Q$ for contact, $A_k$ for the direction through $k$, and $x\equiv_k y$ for agreement on that direction, as in [equations (4) and (5)](Directions.lean).

* Use the [contact recovery rule](echo/RHEchoContact.lean#L21) and the [two incidence searches](ECHO.md). This rule already supplies symmetry and normalization.
* There is a blank $o$. Both $e$ and $f$ contact themselves, $e$ is silent on $A_f$, and agreement on the two directions identifies a row.
* Take $d$ contacting both $e$ and $f$. Such a point is already obtained from [the unit diagram](echo/RHEchoCross.lean#L44), and its [row is unique](RHLocalAnchor.lean#L47). There must be a $c$ contacting $e$ and silent on $A_d$. This one perpendicular incidence remains a requirement. Its [row is forced](diagonal/RHDiagCorner.lean#L20) once agreement is reversible.
* Two paths based at $e$ must give the same product row in either order. The [equivalence](diagonal/RHDiagProducts.lean#L21) gives the exact content of this check. It implies commutation of the paired changes on all rows. In the reverse direction the [tests on the diagonal alone](diagonal/RHDiagTurn.lean#L55) recover commutation using the other hypotheses.
* Two laws govern the reading of intersections. They are stated below.

## How a diagonal measures a sum

For $a,b,c\in A_e$, write $C_k(a,b,c)$ when there is a $t\in A_f$ and a point $x$ satisfying

$$
t\equiv_k b,\qquad x\equiv_e a,\qquad x\equiv_f t,\qquad x\equiv_k c.
$$

This is the entire new [definition](diagonal/RHDiagCross.lean#L21). At $d$, there is [always an answer](diagonal/RHDiagCross.lean#L28), and [its row is unique](diagonal/RHDiagCross.lean#L62). Neither proof uses a displacement, turn, field or arithmetic. Write $a\oplus b$ for the resulting row.

1. **Agreement on the unit.** If $Q(k,e)$ and $C_k(e,b,c)$, then $C_d(e,b,c)$. A reading obtained with first input $e$ keeps its value when expressed at $d$.
2. **Association with the unit.** When the readings involved exist, $(e\oplus a)\oplus b=e\oplus(a\oplus b)$. The Lean statement is relational and accommodates repeated names.

[These laws give two restricted checks](diagonal/RHDiagLaws.lean#L20). Check all inputs at $d$, and inputs on $A_f$ at each $k$ contacting $e$. The [converse](diagonal/RHDiagLaws.lean#L62) uses the restrictions separately. The [transfer proof](diagonal/RHDiagTransfer.lean#L78) holds the first reading fixed while changing the second so that a test at $k$ becomes a test at $d$. Applying this before and after the displacement proves [general agreement](diagonal/RHDiagAgreement.lean#L20).

[Two explicit examples over the complex numbers](READING-EXAMPLES.md) show why both laws matter. Each has exact contact recovery, a perpendicular four-cycle, and the other law. The examples are mathematical arguments outside Lean. The small four-subset table in [the previous comparison](normalize/RHNormalizeFour.lean#L20) illustrates the other issue. Its diagonal operation is Boolean OR, so the two reading laws hold. Its joint contact meets every live point. No point contacting $e$ can be silent on its direction.

## Why the perpendicular output follows

At $c$ the [unit diagram has a predecessor of the blank](diagonal/RHDiagReverse.lean#L20). This yields [reflection of agreement](diagonal/RHDiagReverse.lean#L40) and a [surjective displacement](diagonal/RHDiagSlide.lean#L25). The [diagonal sum agrees with translation](diagonal/RHDiagSum.lean#L21) on the first direction. [Addition commutes](diagonal/RHDiagAddition.lean#L62) by transporting the predecessor through paired changes.

For each $p$ contacting $f$, [pull the blank back](diagonal/RHDiagPencil.lean#L46) through a translation carrying $f$ to $p$. This yields a $q$ contacting $e$ and silent on $A_p$. [Reading the corner](diagonal/RHDiagPencil.lean#L153) determines the perpendicular image of $e$. Two calculations now [add the unit in opposite slots](diagonal/RHDiagNormalized.lean#L23). They give the same comparison at every normalized pair $p,q$. Commutation transports the comparison to [every point](diagonal/RHDiagTurn.lean#L21).

The [selection proof](diagonal/RHDiagClosure.lean#L47) uses these constructions. The [reverse implication](diagonal/RHDiagNeeded.lean#L21) recovers the tests from the solution, and the [membership proof](diagonal/RHDiagClosure.lean#L22) records them on the partner. [Existence](diagonal/RHDiagClosure.lean#L101) supplies one instance without an input field. Necessity from the short return principle remains open.

## Verification

Run `python3 -B audit/check_diagonal.py --inventory` for saved evidence, or omit `--inventory` for the monitored single-worker replay. Run `python3 -B audit/test_diagonal.py` for the dependency checks and the exact example calculations. The [input inventory](verification/diagonal/inventory.tsv) lists every new proposition argument. The [joint ledger](verification/diagonal/totals.json) distinguishes theorem dependencies from the separate [historical comparison](verification/diagonal/claims.tsv).

The 22 modules add 51 theorems, one geometric definition and five compiler-generated pattern matches. All 51 theorem axiom reports are empty. The joint replay checked 15,225 declarations including 12,078 theorem statements in an initially empty kernel, with 89 generated recursors. Both negative controls rejected the altered proofs. The forward implication uses 254 theorems and is checked separately from selection and the model. The historical source comparison still has 169 of 198 named assertions mapped and 29 unmapped. Mapping measures correspondence and does not certify the exact historical statement.
