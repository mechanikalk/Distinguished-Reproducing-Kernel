# Which parts of motion are derived?

[The motion theorem](RHDirectionalSelection.lean#L21) and [the selection theorem](RHDirectionalSelection.lean#L62) start with the same relation $Q$, one positive entry, and the two equalities below. No second mark, displacement, perpendicular output, or preservation of agreement occurs in either input. The [comparison with December 17](../checkpoint/README.md) explains where these tests appeared in earlier proofs.

## What is required of the table

Use the [existing definitions](../profiles/RHViews.lean). $A_e$ is direction (4), and agreement on it is (5). A blank $o$ is a row with no positive entries. The link $\simeq$ says that two ordered pairs agree on every predicate preserved by [simultaneous projection](../profiles/README.md#two-equalities-on-one-relation). The projection test quantifies over possible reference points and outputs. It does not supply any of them.

In detail, a projection takes a pair agreeing in a live direction $f$ to two points in a direction $A_e$ on which $f$ is silent, with $Q(e,e)$. Each point agrees with its own input in a single common direction $k$ that is not silent on $A_e$. Silence means having no contact anywhere in the indicated direction.

**1. Return each entry.** With any probe $x$, read the pair $(x,k)$ through a pair ending at a blank. Test the returned endpoint $z$ against $t$ in reverse order. For every $x,k,t$ require

$$
Q(k,t)\ \longleftrightarrow\
\exists o,d,z,\quad o\text{ blank},\quad
(x,k)\simeq(d,o)\simeq(x,z),\quad Q(t,z).
$$

**2. Reproduce the readings in a direction.** Write $\mathcal V(Q)$ for all tables with the same collections of complete rows and columns in every direction. Each table computes its own directions. To read $R\star S$ at $(i,j)$, match row $i$ of $R$ to a whole row of $Q$ and ask $S$ at the matched row and column $j$. Formally,

$$
(R\star S)(i,j)\ \longleftrightarrow\
\exists b,\ \big(\forall t,\ R(i,t)\leftrightarrow Q(b,t)\big)\land S(b,j).
$$

For every $e$ with $Q(e,e)$ and every point $x$, require one table $T\in\mathcal V(Q)\cup\{0\}$ such that

$$
S(x,a)\ \longleftrightarrow\ (T\star(S\star T))(e,a)
\qquad\text{for every } S\in\mathcal V(Q),\quad a\in A_e.
$$

The same $T$ has to work on both sides of every $S$ and for every column of this direction. The empty table $0$ produces silence. The equation describes a specific evaluation. Its form remains an input to the proof for an arbitrary $Q$.

## What follows

* **From 1 and one contact.** [Two self-contacting references exist](RHBareProjection.lean#L117). Each is silent on the other's direction. [Silence in both directions detects the blank row](RHBareProjection.lean#L141). These proofs use no family of comparisons.
* **From 1 and 2.** The [earlier test on every endpoint and the equality of families](RHDirectionalClosure.lean#L47) follow when there is a contact. In particular every member of $\mathcal V(Q)$ can be read as $T\star T$ with $T$ commuting with every member. The [converse](RHDirectionalClosure.lean#L63) recovers both input equalities. The comparison with the [paired return equation](RHDirectionalReverse.lean#L83) also covers the null table.
* **At every self-contacting reference.** [One second mark](RHDirectionalSelection.lean#L21) works for every point. There is a unit displacement and a perpendicular output. Displacement preserves and reflects agreement in every direction for every pair of outputs. Three turns give the inverse of one turn. This proof precedes selection.
* **Independence of the intermediate table.** [Every generated family occurs and conversely](RHDirectionalClosure.lean#L19). [If two repeated readings agree for $S=Q$ on $A_e$ alone](RHDirectionalClosure.lean#L80), then they agree at every entry for every $S\in\mathcal V(Q)$. This proves uniqueness of the output. It allows different intermediate tables.
* **Selection and recovery.** [The cubic $a=b(1+z)^3$](RHDirectionalSelection.lean#L62) gives both graphs, unique entry by entry at a given unit under the solution criterion. The exponent comparison is over the indicated family of powers. [A normalized solution returns both equalities](RHDirectionalSelection.lean#L41). [An example exists without hypotheses](RHDirectionalSelection.lean#L99), including the recording of the return statement and the recording rule. Existence of that example does not imply that every relation satisfies the two equalities.

### How a single direction suffices

For a live comparison write $H$ for the row match of $T$ and $A$ for that of $S$. [Expanding the two evaluations](RHDirectionalCross.lean#L19) yields $Ax\equiv_e HAH e$ in function notation. The [crossing proof](RHDirectionalCross.lean#L35) uses this for $A=H^{-1}, BH^{-1}, B$, with $B$ an arbitrary partner map. These substitutions relate $H^{-1}x$ to $He$, $BH^{-1}x$ to $HBe$, and $Bx$ to $HBHe$. The proof transports the comparisons between columns of $A_e$ using the paired maps. It never presupposes that the maps commute. The Lean argument uses relations throughout to allow repeated point names. [Coverage and cancellation](RHDirectionalForward.lean#L20) then extend the result to every live row.

### Why the second equality matters

The [real plane argument](../opposed/REAL-PLANE.md) applies to 1. For $Q(x,y)\iff x\cdot y=1$, activity of $k$ on $A_e$ means $k\cdot e\ne0$. The more general projection sends $x$ to $((k\cdot x)/(k\cdot e))e$. It still preserves the difference of a pair agreeing along a perpendicular direction. All the earlier witnessing projections are allowed, so the links still identify exactly equal differences.

Take a unit $e$, $x=a=-e$ and $S=Q$ in 2. The left side is true. A nonempty admissible $T$ has row change $x\mapsto sx$ for a real nonzero $s$ by the paired-change argument. The right side requires $-s^2=1$. The empty table cannot give a positive answer either. This is a paper argument separating 1 from 2. It does not address whether the three motion laws alone follow from 1. Deriving the evaluation from the short English principle remains open.

## Verification

[The new inventory](../verification/directional/inventory.json) contains 31 theorems in six files, with no new source definitions. Lean generated [three pattern matchers](../verification/directional/totals.json). Every new theorem has an empty axiom report. The [empty-kernel replay](../verification/directional/replay.txt) accepted 16,525 declarations and 91 additional generated recursors, checked 13,217 complete theorem recordings and rejected a corrupted selection proof. All 13,186 earlier recorded statements and their dependencies were retained.

The separate motion replay has 1,056 declarations, including 857 theorems. The dependency check excludes the solution, proposition recording and the converse proof. The two-reference proof uses only 49 declarations, including 19 theorems. Its dependencies exclude the family and the operation of reading one table through another.

The verification concerns these Lean propositions. It leaves [the manuscript comparison](../verification/trace-pivot/claims.tsv) unchanged. Recording a proposition within the constructed solution does not remove Lean's underlying rules or establish that the English principle uniquely determines the evaluation.

From the package root, check the saved evidence and six negative controls without launching Lean.

~~~sh
python3 -B directional/replay.py --inventory
python3 -B directional/test_evidence.py
~~~

For a fresh replay, run these in order with a single guarded worker and a 9,536 MiB limit. If the audited base is already built, the first command can be omitted.

~~~sh
python3 -B audit/check_axisread.py
python3 -B directional/replay.py
python3 -B directional/replay.py --compare
~~~
