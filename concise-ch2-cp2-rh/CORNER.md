# When does the perpendicular point exist?

The [classification theorem](corner/RHCornerNeeded.lean#L50) has two outcomes under the same comparison tests.

* **Four rows.** Up to repeated names, every point has one of the four rows below. No mark gives a solution.
* **A solution.** The construction produces a point $d$ with $Q(d,e)$ and $\neg Q(d,d)$ and a solution at $e$. The [construction before selection](corner/RHCornerInputs.lean#L22) supplies the missing point $c$ with $Q(c,e)$ and no contact on $A_d$.

The [four-point instance](corner/RHCornerExample.lean#L22) passes the common tests. It also satisfies the boxed recognition rule, admits a unit displacement everywhere and preserves forward agreement. The joint point has no perpendicular output. A nonempty state with live contacts can therefore fall into the first case.

## What the theorem assumes

Write $Q$ for contact, $A_k$ for direction and $x\equiv_k y$ for agreement, as in [equations (4) and (5)](Directions.lean). A point is live if it has at least one contact.

1. [Contact recovery](echo/RHEchoContact.lean#L21) holds, and $Q(e,e)$.
2. Each reading of $x$ on $A_k$ has a representative $a\in A_k$ with $x\equiv_k a$. Two points outside one another's direction have a common contact.
3. Exchanging the order of the two [paths based at the unit](diagonal/RHDiagProducts.lean#L21) leaves the output row unchanged.
4. Some $f$ contacts itself, $e$ is silent on $A_f$, and agreement on $A_e$ and $A_f$ together identifies a row.
5. The [two reading laws](DIAGONAL.md) hold at every joint contact of $e,f$. They transfer a reading with the first input $e$ to the joint direction and associate the diagonal sum with $e$.

The [projection argument](corner/RHCornerProject.lean#L20) produces a blank $o$ by representing the reading of $e$ on $A_f$. It also answers the directional contact search. The [converse](corner/RHCornerProject.lean#L42) reconstructs projection from a blank and that search. This exchange makes the role of projection explicit. The [joint point](corner/RHCornerProject.lean#L55) exists by the common-contact test and its [row is unique](RHLocalAnchor.lean#L47).

The [equivalence for a solution](corner/RHCornerCriterion.lean#L20) includes one additional condition

$$
\neg\bigl(\forall x,y,\; Q(x,y)\ \Rightarrow\ Q(x,x)\bigr).
$$

This excludes the four rows. It names no witness. Under the common tests Lean computes a witness whenever the condition holds. [The converse](corner/RHCornerNeeded.lean#L23) proves it from a solution. Whether the short principle $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ justifies these restrictions on evaluation is still open. The counterexample tests a static table. Its applicability to a proposed dynamics depends on how evaluation is defined.

## How the split works

Use $a\oplus b$ for the unique row obtained by [reading an intersection on the diagonal](diagonal/RHDiagCross.lean#L21). The calculation is on rows throughout. The proof has no scalar field, negative unit or assumption of invertibility.

* The joint point contacts itself exactly when [the unit is idempotent](corner/RHCornerUnit.lean#L43), $e\oplus e=e$.
* For live $a,z$ on the first axis, [solve](corner/RHCornerSolve.lean#L38) $a\oplus b=z$ by intersecting the tests of the first and diagonal readings. Similarly [solve](corner/RHCornerSolve.lean#L58) $x\oplus e=z$ for every live $z$. Neither missing input has to be live. [Transport by paired changes](corner/RHCornerTransport.lean#L43) extends association at the unit to any live first input.
* [Compute](corner/RHCornerSplit.lean#L28) $a=e\oplus e$. If $a$ is blank, the intersection giving that sum is already the required $c$. Otherwise solve $a\oplus b=e$ and inspect $z=e\oplus b$. A blank $z$ again supplies $c$. For live $z$, association gives $e\oplus z=e$. Solve $x\oplus e=z$. If $x$ is live, then

$$
z\oplus z=(x\oplus e)\oplus z=x\oplus(e\oplus z)=x\oplus e=z.
$$

If $x$ is blank, $z$ is the unit and the same idempotence follows directly. Transporting back gives $e\oplus e=e$. Conversely, if the perpendicular $c$ exists, some $e\oplus b=o$. Idempotence would give $e=e\oplus o=(e\oplus e)\oplus b=o$. Hence [the two outcomes are exclusive](corner/RHCornerSplit.lean#L81). The proof never invokes excluded middle to decide $Q(d,d)$.

## Why just four rows remain

Suppose $e\oplus e=e$. Take any live first-axis value $z$ and solve $x\oplus e=z$. A blank $x$ gives $z=e$. Otherwise transport idempotence to $x$ and solve $x\oplus b=e$. Then

$$
e=x\oplus b=(x\oplus x)\oplus b=x\oplus(x\oplus b)=x\oplus e=z.
$$

Thus [every live value on the first direction equals the unit on rows](corner/RHCornerCollapse.lean#L21). A paired comparison fixing a live row fixes every row. This [propagates the collapse](corner/RHCornerCollapse.lean#L44) to all live directions. Each of the two marked readings therefore records only presence or absence. Together they separate rows, and [contact has exactly this table](corner/RHCornerBoolean.lean#L20).

| $Q$ | $o$ | $e$ | $f$ | $d$ |
|---|---|---|---|---|
| $o$ | 0 | 0 | 0 | 0 |
| $e$ | 0 | 1 | 0 | 1 |
| $f$ | 0 | 0 | 1 | 1 |
| $d$ | 0 | 1 | 1 | 1 |

The values 0 and 1 denote absence and presence of contact. Each live point contacts $d$. [The additive inverse in a solution](normalize/RHNormalizeDense.lean#L51) precludes such a universal contact.

## What still enters selection

The [forward implication](corner/RHCornerInputs.lean#L60) recovers all three motion statements. It uses the common tests and the exclusion of universal self-contact on live points. The [archived datum equivalence](corner/RHCornerCriterion.lean#L76) retains its sign and naming conventions. [Selection](corner/RHCornerClosure.lean#L47) determines both tables under those conventions. The [membership theorem](corner/RHCornerClosure.lean#L21) recovers the conditions on the partner. [An instance exists](corner/RHCornerClosure.lean#L103) without a supplied field. None of these results proves that every relation satisfying point recognition is a solution.

## Verification

The thirteen modules add 39 theorems and no mathematical definitions. All 39 have empty axiom reports. The [inventory](verification/corner/inventory.tsv) distinguishes four generated pattern matches and records every theorem's proposition arguments. A single argument can contain many conjuncts. The [normalized criterion](corner/RHCornerCriterion.lean#L20) displays them. An empty list of axioms for this equivalence does not discharge its right-hand conditions.

The [joint ledger](verification/corner/totals.json) records 15,268 declarations and 12,117 theorem statements replayed in an empty environment at trust level zero, with 89 generated recursors. The replay excludes Mathlib dependencies, axioms and proof holes. It rejected a corrupted existence proof and an incorrect inventory translation. The [split before motion](corner/RHCornerInputs.lean#L22) uses 100 theorems. Its dependency check excludes shifts, turns, field models and solutions. The construction of both motions uses 280 theorems. The application inventory records 7,699 distinct theorems applied and 14,020 supplied proposition arguments. These counts measure proof use. The [historical comparison](verification/corner/claims.tsv) still maps 169 of 198 named assertions with 29 unmapped. The mapping does not establish the exact source statements.

Run `python3 -B audit/check_corner.py --inventory` to check saved evidence and `python3 -B audit/test_corner.py` to check regression cases. Omitting `--inventory` performs the guarded serial Lean replay. The checker compares earlier declarations and proof arguments with the saved diagonal ledger. The regression suite also checks that the classification and the example use identical common tests and that selection adds exactly the displayed exclusion to those tests.
