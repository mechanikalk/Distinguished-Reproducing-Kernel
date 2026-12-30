# Where the motion properties are proved

The [forward proof](transport/RHTransitRectangle.lean#L93) derives the two outputs and agreement at the same reference. The [stronger theorem](transport/RHTransitMotion.lean#L37) identifies the unit step with addition by the unit and proves preservation and reflection of agreement for **all** inputs and directions. Both start with the same three tests on $Q,e$.

| Starting statement | What Lean gives |
|---|---|
| $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ | Exact equality of the specified comparisons. Deriving the particular evaluation and the three tests remains open. |
| Equations (4), (5) and $x\sim k\iff x\in A_k\land x\equiv_k k$ | Row recognition. [Even with a blank, a unit and a four-cycle](RHCancelBoundary.lean#L38), there need not be a solution. |
| Return of all readings, a common direction and the projection equality below | [The normalized solutions](transport/RHTransitCriterion.lean#L19). |
| These tests after normalization, plus presentation and first-axis naming checks | [The archived input](transport/RHTransitCriterion.lean#L70) after quantifying over the mark. [Both kernel graphs and their uniqueness](transport/RHTransitClosure.lean#L45) at that mark. |

## Why the frame came up again

The December 17 reversal and cycles archives and the December 18 dual frames archive contain identical copies of the base archive. Its SHA-256 is `618c668fa2e65a4d490169ff3dcfd71e58258a196d5876d885b77edd27d6fbcb`. The historical definition in Datum.lean asks for a frame containing a shift and a turn. The selection theorem `hs_exact_joint_selection` in Selection.lean takes that input. Its result still holds. In a later [normalized criterion](normalize/RHNormalizeCriterion.lean#L60), local outputs and a test of agreement occur on the right of an equivalence.

[The table proof](table/RHTableSplit.lean#L139) supplies that right side. Reading the intermediate theorem alone misses its supplier. The new entry point has the same conclusion as the table proof. [Recovering the tests within a solution](transport/RHTransitClosure.lean#L21) and deriving them for an arbitrary state are different implications.

## The projection equality

Use [directions $A_k$ and agreement $\equiv_k$](Directions.lean) from (4) and (5). A row is live if it has a contact. Join two ordered pairs $(x,y)$ and $(a,b)$ by an edge whenever

* there is a live $f$ silent on $A_e$ with $x\equiv_f y$,
* $a,b\in A_e$, and
* there is a $k$ contacting $e$ with $x\equiv_k a$ and $y\equiv_k b$.

[ProjectionLink](transport/RHTransitLink.lean#L22), written $\simeq$, means every predicate on pairs that is constant along those edges gives the same answer at the two pairs. An edge can be traversed either way. In a finite graph the test is membership in the same connected component.

The first two [table tests](TABLE.md) stay unchanged. Each cell must be reproduced at every live reference and at $e$, with the same readings under paired changes. Each pair of inputs must agree in a direction whose row has a contact and a missing contact. The third test becomes

$$
\boxed{ Q(e,b)\quad\Longleftrightarrow\quad (a,e)\simeq(a,b)
       \qquad(a,b\in A_e). }
$$

This compares an original contact with the answer after projecting pairs. It restricts $Q$. It is an [equivalent replacement](transport/RHTransitCriterion.lean#L32) for the rectangle comparison in the joint criterion.

If two linked pairs start at the same $a$ on $A_e$, their endpoints give identical contact answers at $e$. Follow the link from $(a,e)$ to one and then to the other. [Projecting two pairs](transport/RHTransitCompare.lean#L20) onto the same two names links the originals. A chain through three pairs now gives the [contact answer](transport/RHTransitCompare.lean#L64) at the missing corner of a rectangle.

[Pull back all six points](transport/RHTransitRectangle.lean#L21) through an arbitrary paired change and repeat the argument. Interchanging the two sides supplies the reverse implication. Thus [the whole comparison](transport/RHTransitRectangle.lean#L50) follows before construction of either motion. The earlier [proof](TABLE.md) now supplies both outputs.

## How addition appears

For any blank $o$ the [addition theorem](transport/RHTransitCriterion.lean#L86) gives

$$
(o,a)\simeq(x,y)\quad\Longleftrightarrow\quad
\operatorname{IntrinsicSum}_Q(a,x,y),\qquad a\in A_e.
$$

Here $x$ can be anywhere in the state. The graph is total and onto, and each output is unique up to its contact row. For $a=e$ the graph coincides with the original local displacement. At the same marks the third iterate of the perpendicular graph is its inverse.

This identification uses the solution already derived. A [slide closed under output row equality](transport/RHTransitValue.lean#L21) provides a predicate invariant along every edge. Conversely [three projections](transport/RHTransitSlide.lean#L51) connect $(o,a)$ to $(x,y)$ when $y$ is the translated point. Project $x$ at $e$, read its representative from the transverse axis at a common contact, and read that transverse point at $e$ as the blank. The slide carries the three readings to the other endpoint.

## A short failure to reproduce

The [19-point example](REREAD-EXAMPLES.md) passes point recognition and the first two table tests. At $e=1$, the pair $(7,4)$ agrees in direction $4$. Project it at $7$ and at $1$.

$$
(1,1)\ \longleftarrow\ (7,4)\ \longrightarrow\ (1,0).
$$

The starting name returns to $1$, but $Q(1,1)$ holds and $Q(1,0)$ fails. The projection equality excludes this table. The [finite checks](audit/test_transport_examples.py) also find the expected addition graphs for every axial increment on two planes modulo 3 and 7. The plane modulo 3 fails cell return even though its addition graph works. These are independent Python checks.

## Verification

The [inventory](verification/transport/inventory.tsv) records 26 theorem statements, one definition and two generated match helpers. The definition and theorems have empty Lean axiom lists. The [input audit](verification/transport/criterion.tsv) expands the hypotheses and the [dependency check](audit/check_transport.py) rejects the use of a solution, a frame or the model to derive the initial motion properties. The stronger identification with addition uses the solution downstream.

The [joint replay](verification/transport/totals.json) checked 15,921 declarations, including 12,716 theorem statements, with 89 generated recursors in an empty kernel. It rejected a corrupted existence proof and a wrong inventory translation. The [historical comparison](verification/transport/claims.tsv) is unchanged. It has 185 comparisons among 198 named assertions, including partial results and corrections, with 13 unmapped. An empty axiom list does not remove the displayed hypotheses of a theorem.

Run these checks from the package root.

~~~sh
python3 -B audit/check_transport.py --inventory
python3 -B audit/test_transport.py
python3 -B audit/test_transport_examples.py
~~~

Omit `--inventory` for a new replay with one guarded Lean worker and a 9,536 MiB resident memory limit.
