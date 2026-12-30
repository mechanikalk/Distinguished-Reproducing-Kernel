# What the original cell return already proves

**Square roots come from the earlier return equation.** The [previous reduction](WEAVE.md) showed that eight tests on points leave the existence of square roots as the exact condition for normalized selection. The [older cell equation](recovery/RHRecoveryTests.lean#L22) supplies them. In fact, [one paired change has a square root on the entire table](reread/RHRereadSquare.lean#L41), in both slots at once. This result uses the cell equation alone.

The distinction is the scope of the equality. Testing whether an entry equals the unit retains one bit. Returning all values includes the answer to every comparison with that entry. The [nine-point calculation](REREAD-EXAMPLES.md) preserves the entire dot product under a quarter-turn, yet one entry cannot be produced by reading opposite outputs of a cell. The distinction concerns **how the next comparison is produced**.

## The reading

Write $Q(x,t)$ for a contact, $x\sim y$ for identical rows and $e$ for the reference. A live row has a contact. A blank row has none. The [two directional formulas](Directions.lean) are

$$
x\in A_k\iff x\sim k\ \lor\ \neg\exists t\,(Q(k,t)\land Q(x,t)),
\qquad
x\equiv_k y\iff\forall t\in A_k,\ Q(x,t)\leftrightarrow Q(y,t).
$$

A [paired change](RHRepeatReading.lean#L15) consists of two relations on points. Each has an output everywhere, is onto and keeps membership in every direction. Together they preserve and reflect contacts. [Two cells match](RHRepeatReading.lean#L19) if applying the first component of every such change to their first arguments always gives the same contact answer. This quantifies over all pairs, without choosing a displacement or turn.

Write $R(x,y;a)$ for the [existing reading](RHReadingRaw.lean#L18) at $e$. It says $a\in A_e$, the cells $(x,y)$ and $(e,a)$ match, and either $a$ is blank or some paired test detects a contact at $(x,y)$. A reading can have multiple names for the same row.

**Cell return** means that for every $(x,y)$ there are $p,q,u,v$ with $R(p,q;u)$ and $R(q,p;v)$ such that

$$
Q(y,x)\iff R(v,u;e),\qquad
\forall a,\quad
\bigl(a\in A_e\land (x,y)\text{ matches }(e,a)\bigr)\iff R(v,u;a).
$$

The [earlier proof](RHSelfReturn.lean) gives symmetry, $Q(e,e)$ and total readings. The new [proof of determination by the reference](reread/RHRereadCell.lean#L40) is short. To compare two actions at an arbitrary row $x$, read $(x,t)$ once for each column $t$. If the actions agree at $e$, both answers agree against $t$. Thus a root constructed at $e$ squares to the prescribed action at every input. Surjectivity and contact preservation then give the second component. The theorem handles duplicate names explicitly.

## The remaining conditions

The [normalized equivalence](reread/RHRereadCriterion.lean#L22) has seven clauses. It is a characterization of solutions. The short English principle does not currently supply every clause.

| Test | Requirement |
|---|---|
| 1. Cell return | Return all readings of every cell through two opposite readings, as above. |
| 2. Point return | Let $P(Q)(x,k)$ mean $x\in A_k$ and $x\equiv_k k$. Require $P(P(Q))=P(Q)$ entry by entry. |
| 3. Reciprocal perpendicularity | For $Q(e,k)$ and live $x$, if $x$ has no contact on $A_k$, then $k$ has none on $A_x$. |
| 4. Order at the unit | If $R(a,e;x)$ and $R(b,e;y)$, then $R(a,y;z)\iff R(b,x;z)$ for every $z$. |
| 5. Nontriviality | Two live rows have no common contact. |
| 6. Common reading | Every pair of rows agrees in at least one live direction. |
| 7. Composition | The two orders of [intersection reading](diagonal/RHDiagCross.lean#L21) have exactly the same outputs at the specified contacts. |

Here is why four of these belong together.

* With **1**, test **3** is [equivalent to recovering equation (5)](reread/RHRereadReading.lean#L68) at every live $k$. In symbols, $x\equiv_k y$ exactly when $R(k,x;a)\iff R(k,y;a)$ for every $a$. This also recovers [a paired change between any aligned live points](reread/RHRereadOrbit.lean#L69). The proof first rules out the absence of such a change. An actual cell report then supplies a witness constructively.
* With **1 and 3**, test **2** is [equivalent both to the boxed point law and to anisotropy](reread/RHRereadPoint.lean#L81). A diagonal reading is blank exactly at a blank point. These three tests [supply roots in every live direction](reread/RHRereadPoint.lean#L98).
* With **1**, test **4** is [equivalent to exact preservation of the entire reading](reread/RHRereadTranspose.lean#L99) by every paired change. Testing just the unit row is equivalent. The same test gives [commutation of the changes on rows](reread/RHRereadTranspose.lean#L72). This comparison of two readings uses no multiplication or conjugation symbol.

Tests **5–7** let the proof put the roots on the [previous point paths](reread/RHRereadPaths.lean#L72) before using test 4. Together the seven tests [supply the previous nine](reread/RHRereadInputs.lean#L22) and [derive the three motion properties](reread/RHRereadInputs.lean#L66). The latter are a displacement and perpendicular output at each point, and preservation of agreement with first-axis inputs at references contacting $e$. The [marked form](reread/RHRereadCriterion.lean#L60) retains the separate presentation and naming checks. [Selection](reread/RHRereadClosure.lean#L51) supplies both graphs up to entrywise equality and the frame with the full shift law. [Existence](reread/RHRereadClosure.lean#L110) supplies a model. The [membership theorem](reread/RHRereadClosure.lean#L21) recovers the conditions on the partner's contacts.

Each clause has a [separate example](REREAD-EXAMPLES.md) passing the other six. Six are finite evaluations in Python. The seventh is a quaternionic argument outside Lean. These examples test these particular clauses. They leave open whether a more basic specification of evaluation implies them together.

## Audit

No new mathematical definition, axiom or Mathlib import was added. The [seven tests](verification/reread/criterion.tsv) expand to ten named definitions, including the older tests that quantify over relations. The [previous point-only criterion](weave/RHWeaveCriterion.lean#L22) remains available. The marked hypothesis expands to sixteen definitions. The syntax check distinguishes the outer point quantifiers from the relation quantifiers inside the two audited cell formulas.

All [47 new theorems](verification/reread/inventory.tsv) have empty axiom lists. Lean generated two match helpers. The [joint replay](verification/reread/totals.json) checked 15,760 declarations including 12,571 theorem statements in an empty kernel, with 89 generated recursors. It rejected a corrupted existence proof and an incorrect inventory translation. The dependency checks isolate which statements use the original cell equation alone and which depend on geometry. The [historical comparison](verification/reread/claims.tsv) retains 182 of 198 assertions with an internal correspondence, including partial comparisons. Sixteen remain unmapped. Proving an implication and recovering its conclusions in a model leave the hypotheses of the implication visible.

Run the following from the separate package root.

~~~sh
python3 -B audit/check_reread.py --inventory
python3 -B audit/test_reread.py
python3 -B audit/test_reread_examples.py
~~~

Omit the inventory flag for a fresh replay. The checker runs one Lean process at a time and stops it at 9,536 MiB resident memory.
