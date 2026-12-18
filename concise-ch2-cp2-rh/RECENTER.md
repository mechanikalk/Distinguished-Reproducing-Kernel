# Which motions follow from return?

[The main proof](recenter/RHRecenterMotion.lean#L21) takes a relation $Q$, one positive entry somewhere in it, and two rules for reading the relation back. There is no distinguished point in its hypotheses. The theorem gives a unit and proves all three motion properties at **every** unit. It also identifies a single graph for addition throughout the state.

## Why the same three statements appeared again

On December 17 [the cycle theorem](RHCycleLaws.lean#L77) started from the archived input. That input included a frame. [The model](RHCycleLaws.lean#L85) proved existence of a relation satisfying it. Both results stand. The [archive comparison](TRANSPORT.md) records the identical base proof across the two days.

In the [intermediate criterion](normalize/RHNormalizeCriterion.lean#L60), the two outputs and preservation of agreement appear on the right side of an equivalence. The [table proof](table/RHTableSplit.lean#L139) derives that entire side. The [projection proof](transport/RHTransitRectangle.lean#L93) supplies its input. The [new proof](recenter/RHRecenterInputs.lean#L69) in turn supplies the projection proof. Stopping at the intermediate criterion incorrectly counts three results as outstanding assumptions.

| Question | Checked result |
|---|---|
| Does any such state exist? | [Yes](recenter/RHRecenterClosure.lean#L97), with both return rules and the three consequences on the normalized face. |
| Which relations have a normalized solution? | [Exactly](recenter/RHRecenterUnmarked.lean#L70) those with a contact and the two rules below. |
| Are the literal names of the kernels forced? | [At a fixed mark](recenter/RHRecenterClosure.lean#L51) with the presentation and naming conditions, both graphs are determined pointwise. |
| Does the short equality $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ force these rules? | Open. Equality specifies what is preserved. One must still justify the particular evaluation of the table. |

## Two return rules on the relation

Call a row live if it contains a contact and blank if it contains none. Call $i$ a unit if $Q(i,i)$. Use the [directions and agreement](Directions.lean) of (4) and (5).

**1. Read every cell back.** Use $R_k(x,y;a)$ for the [reading](RHReadingRaw.lean#L18) of cell $(x,y)$ at reference $k$ with name $a$. For each live $k$ and each $x,y$ there must be two names $u,v$ such that

$$
 R_k(k,u;u),\qquad R_k(u,k;v),\qquad
 Q(y,x)\ \Longleftrightarrow\ R_i(v,u;i)\quad\text{for every unit }i.
$$

The same two names must reproduce every comparison. For each [paired change](RHRepeatReading.lean#L15) taking $x,y$ to $p,q$, and each $a$,

$$
 a\in A_k\ \land\ [p,q]=[k,a]
 \quad\Longleftrightarrow\quad R_k(v,u;a).
$$

Here equal brackets mean that all allowed first components give the same contact answers. The paired changes are tests quantified over relations that are total and onto, preserve membership of each direction, and together preserve and reflect contacts. This is a substantive restriction. It supplies neither a displacement nor a perpendicular map as data.

**2. Recover every contact through a blank.** Write $(x,y)\simeq(u,v)$ for [PairLink](recenter/RHRecenterLink.lean#L21). Take the [projection edges](TRANSPORT.md) at all units together. A predicate on pairs that is constant across every such edge must give the same answer on the two pairs. This definition uses only $Q$, directions and agreement. Require, for all $x,y,t$,

$$
Q(y,t)\quad\Longleftrightarrow\quad
\exists o,a,z,\quad o\ \text{blank},\quad
(x,y)\simeq(a,o)\simeq(x,z),\quad Q(z,t).
$$

The [split theorem](recenter/RHRecenterLink.lean#L59) identifies exactly what this requires. For every live $y$ and every $x$, the pair $(x,y)$ must link to some pair ending at a blank. Linked pairs with the same start must have endpoints with identical contact rows. The [finite tests](audit/test_recenter_examples.py) separate the two requirements. A ten-point table has no collisions but fails coverage. The nineteen-point table has coverage but links $(1,1)$ to $(1,0)$ through $(7,4)$, although their endpoints disagree at $1$.

**Why a positive entry matters.** With no contacts [both rules are vacuous](recenter/RHRecenterUnmarked.lean#L90). Given one hit, the second rule alone [forces a unit](recenter/RHRecenterUnmarked.lean#L21). The predicate “the second row is blank or a unit exists somewhere” holds at the blank end of a link. It is invariant because each projection is made at a unit. At the live end the blank alternative fails.

## Which statements are conclusions?

The [common direction](recenter/RHRecenterDirection.lean#L50) follows by applying an invariant predicate again. At each projection the two entries agree in a live transverse direction. Its row misses the unit. Agreement holds on the projected side too, by the first rule. A pair ending in a live row that reaches a blank must therefore have a common direction. The first rule handles the remaining blank cases.

One implication of the [unit test](recenter/RHRecenterDirection.lean#L75) follows by projection. The [other implication](recenter/RHRecenterInputs.lean#L19) follows by cancellation at a common start. Together these supply all the previous hypotheses. The [motion theorem](recenter/RHRecenterMotion.lean#L21) gives a common transverse reference $f$ for the two outputs. It proves that displacement preserves **and reflects** agreement for arbitrary inputs at every reference. It also identifies the inverse of the perpendicular turn with three forward turns.

Only after the solution has been constructed do we identify the [difference](recenter/RHRecenterDifference.lean#L73) and [sum](recenter/RHRecenterDifference.lean#L59). For any blank $o$,

$$
(x,y)\simeq(u,v)\quad\Longleftrightarrow\quad
\exists a,\ a+x=y\ \land\ a+u=v,\qquad
(o,a)\simeq(x,y)\quad\Longleftrightarrow\quad a+x=y.
$$

Here $+$ denotes the recovered intrinsic sum relation. Both inputs may be off the original marked direction. The [output row](recenter/RHRecenterReturn.lean#L21) is unique, and the [boxed point law](recenter/RHRecenterReturn.lean#L49) holds at every starting point. Conversely, any normalized solution gives [both rules](recenter/RHRecenterUnmarked.lean#L51), including simultaneous readback at every unit.

## What remains separate

* [The units form one orbit](recenter/RHRecenterMotion.lean#L53) under symmetries preserving both comparisons. [Different units can still give different named tables](RHActUnit.lean#L59).
* The [archived input](recenter/RHRecenterMotion.lean#L81) also addresses the presentation of the two faces and literal uniqueness of names on the first axis. Those conditions stay explicit for the marked selection theorem.
* [Membership](recenter/RHRecenterClosure.lean#L21) recovers the tests and the motions on the partner relation of the solution. The proof of the forward motion implication does not use membership. The [four-coordinate example](RHCancelBoundary.lean#L38) shows why point recognition, a blank, a unit and a four-cycle alone cannot replace the joint tests.

## Verification

The [proof inventory](verification/recenter/inventory.tsv) lists 37 new theorems, one definition and two generated match helpers. All 37 theorem statements and the definition have empty Lean axiom lists. The [hypothesis inventory](verification/recenter/criterion.tsv) expands the rules, including the quantification over paired relations. [Dependency checks](audit/check_recenter.py) exclude a solution, the frame, intrinsic addition and the existence model from the initial derivation of the motion properties. The stronger theorem also identifies addition and uses the constructed solution for that identification.

The [joint replay](verification/recenter/totals.json) checked 15,961 declarations including 12,753 entire theorem statements in an empty kernel with 89 generated recursors. It rejected a corrupted existence proof and an incorrect inventory translation. The historical [manuscript comparison](verification/recenter/claims.tsv) remains at 185 of 198 named assertions, including partial results and corrections. Thirteen remain unmapped. Empty axiom lists leave the hypotheses in each theorem statement intact.

Run the saved evidence and regression checks from this package.

~~~sh
python3 -B audit/check_recenter.py --inventory
python3 -B audit/test_recenter.py
python3 -B audit/test_recenter_examples.py
~~~

Omit `--inventory` for a new single-worker Lean replay with the 9,536 MiB resident memory guard.
