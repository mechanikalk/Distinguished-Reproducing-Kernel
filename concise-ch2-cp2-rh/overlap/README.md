# From one shared contact to the two cubic graphs

[The current selection theorem](RHOverlapSelection.lean#L59) gives the same two graphs as [the earlier theorem](../directional/RHDirectionalSelection.lean#L62). The equivalent local test only looks on a unit's own direction and at pairs of units. Where there is a reading, one shared positive column per comparison is sufficient. Lean recovers agreement at every column of the direction, for every input point.

There are two separate questions. How does each positive answer return? Can we settle whether any answer exists? [The weaker equations](#entry-by-entry-return) reproduce individual entries. [The exact remaining proposition](RHOverlapSelection.lean#L140) identifies what would be needed to get the same general selection theorem from those equations alone.

The [December 17 tests](../checkpoint/DECEMBER-17.md) and the [full directional equalities](../checkpoint/RHMotionComparison.lean#L33) accept exactly the same tables. That result carries over to the local test by [equivalence](RHOverlapLocal.lean#L118). The entry-by-entry investigation below is a separate attempt to reduce the input further.

## Starting with the contact table

Take a binary relation $Q$ with one positive entry. Write $x\sim k$ for equality of the complete rows and use the [original definitions](../Directions.lean#L8)

$$
x\in A_k \iff x\sim k\ \lor\ \neg\exists t,\ Q(k,t)\land Q(x,t),
\qquad
x\equiv_k y \iff \forall t\in A_k,\ Q(x,t)\leftrightarrow Q(y,t).
$$

A unit is any $e$ with $Q(e,e)$. A blank $o$ has no positive entry in its row. Use the [same projection test](../profiles/RHViews.lean#L21) as before. Two pairs are linked, written $\simeq$, when every predicate invariant under simultaneous projection agrees on them. In a projection the inputs agree in a live direction silent on $A_e$. Each output lies on $A_e$ and agrees with its own input in the same direction active on $A_e$.

The first return equality is unchanged. For all $x,k,t$,

$$
Q(k,t)\iff \exists o,d,z,\quad o\text{ blank},\quad
(x,k)\simeq(d,o)\simeq(x,z),\quad Q(t,z).
$$

### Consequences of this equality alone

* The [boxed point law](RHProjectionPoint.lean#L33) $x\sim k\iff x\in A_k\land x\equiv_k k$ follows, together with [exact iteration](RHProjectionPoint.lean#L43). The proof does not use any second equality.
* [Equality of the two rows of a pair](RHProjectionPoint.lean#L50) is preserved and reflected along every link.
* Whenever $Q(k,t)$ for some $t$, the relation $(x,k)\simeq(d,o)$ [produces a difference](RHProjectionDifference.lean#L55) for every $x$ and every blank $o$. It [vanishes exactly on equal rows](RHProjectionDifference.lean#L65). Two input pairs give the same difference up to row equality [exactly when linked](RHProjectionDifference.lean#L79), provided the second row of the first pair has a contact and both differences are represented. [Subtracting a fixed live row is cancellative](RHProjectionDifference.lean#L96).
* [Reversing the two slots](RHProjectionDifference.lean#L120) gives the opposite and reversing again recovers the original row. The theorem distinguishes a proof of nonblankness from a specified positive entry.

These statements do not assert that subtraction preserves directional agreement or that every point has the selected perpendicular output. The full motion theorem uses the next test as well.

## The local test that gives selection

Use [the existing operations](../profiles/RHViews.lean). The family $\mathcal V(Q)$ comprises tables with the same collections of complete rows and columns in each direction. Each table computes its own directions. Write $R\star S$ for matching a row of $R$ to a full row of $Q$ and querying $S$ there.

For a unit $e$, test $x$ only if $x\in A_e$ or $Q(x,x)$. Require one of the following.

1. The row of $x$ is silent on $A_e$.
2. There is a single $T\in\mathcal V(Q)$ such that for every $S\in\mathcal V(Q)$ there is a column $a\in A_e$ with
   $$
   S(x,a)\ \land\ (T\star(S\star T))(e,a).
   $$

The column may depend on $S$. The [equivalence proof](RHOverlapLocal.lean#L118) shows that this accepts exactly the same tables as the earlier full directional equality. The proof uses an even smaller part of the test between two units. When $x$ is off the reference direction, [only the case $S=Q$](RHOverlapLocal.lean#L17) is used to decide whether that direction has a contact.

### Why this works

If $x\in A_e$, the two tested rows are represented by rows of $Q$ in compatible directions. By the definition of $A$, two such rows that share a positive column must agree exactly. [This step](RHOverlapColumn.lean#L19) works for any symmetric table. The shared column can even be outside the reference direction. Applying the test first at $S=Q$ [reaches each live row on the axis](RHOverlapColumn.lean#L47).

[Each live direction can now be represented by a unit](RHOverlapSupport.lean#L44). A decision about two units therefore [transports to two live rows](RHOverlapSupport.lean#L57). To treat an arbitrary point $x$, [use the link from $(x,e)$ to a pair ending at a blank](RHOverlapSupport.lean#L74). At the projected end the status of the first row can be settled on the axis. At the original end a transverse contact makes the first row live. In the silent case cancellation identifies the first row with its projection. This supplies either a blank proof or a positive entry without a general law of excluded middle.

Finally, one positive contact of $x$ in $A_e$ [identifies a representative on that direction](RHOverlapRead.lean#L18). Every admissible test agrees there with the original reading of $x$. This [recovers the full directional equation](RHOverlapRead.lean#L39), including the silent case.

The [same input gives displacement, a perpendicular output and preservation and reflection of agreement](RHOverlapSelection.lean#L20) before selection. [Selection](RHOverlapSelection.lean#L59) gives the unique normalized graphs at each unit by the same cubic $a=b(1+z)^3$. [A solution recovers the input](RHOverlapSelection.lean#L36). [An example with no hypotheses](RHOverlapSelection.lean#L98) records the input and recording rule.

## Entry by entry return

Here is a second formulation worth separating from the previous theorem. Keep the positive entry and the first equality. For $Q(e,e)$, $x\in A_e$, $S\in\mathcal V(Q)$ and any column $a$, take the equation

$$
S(x,a)\iff\exists T\in\mathcal V(Q),\,b,\quad
Q(x,b)\land(T\star T)(e,b)\land(T\star(S\star T))(e,a).
$$

There is no initial choice of $T$ common to the entire family. [At a positive entry of $Q$](RHOverlapEntry.lean#L86), the forward direction gives a witness. With that witness fixed, the reverse implication produces a common positive column for every $S$. [The converse calculation](RHOverlapEntry.lean#L62) gives the displayed equation back.

[The two entry equations](RHOverlapSelection.lean#L116) have the following consequences before any decision about local incidence.

* [The admissible comparisons commute](RHOverlapExchange.lean#L92). In the proof, a positive answer in either order supplies the live row needed to exchange the two comparisons.
* [Every unit has a perpendicular unit](RHOverlapPolar.lean#L56). Silence on one direction is [equivalent](RHOverlapPolar.lean#L73) to the following implication for the other unit. If its row and the tested row have a common contact, their rows coincide. With the local test above, this becomes [exact polarity between the two directions](RHOverlapPolar.lean#L114).
* [The equation propagates](RHOverlapEntry.lean#L102) to **arbitrary** $x$ when $a,b\in A_e$. [Any two successful choices](RHOverlapDecision.lean#L27) then reproduce identical answers for every comparison and every column of that direction.

### What remains from the weaker equations

Write $P(e,x)$ for “some $a\in A_e$ has $Q(x,a)$.” At a given $e,x$, [having one uniform witness, including the empty alternative](RHOverlapDecision.lean#L38), is equivalent to $P(e,x)\lor\neg P(e,x)$. Lean proves [pointwise double negation](RHOverlapDecision.lean#L65). This alone supplies neither alternative.

Under the two entry equations, [existence of a normalized solution on the given table](RHOverlapSelection.lean#L140) is equivalent to

$$
\forall e,x,\qquad Q(e,e)\land(x\in A_e\lor Q(x,x))\ \Longrightarrow\ P(e,x)\lor\neg P(e,x).
$$

The disjunction is a logical decision in Lean's proposition universe. It does not supply an executable search over a potentially infinite type. A proof for every table satisfying only the two entry equations remains open. So does derivation of the two evaluations from the short English principle. The [unconditional example](RHOverlapSelection.lean#L159) proves the disjunction and records it with the entry equations in that solution. That example settles existence for one table.

## Verification


[The kernel replay](../verification/overlap/replay.txt) checked 16,968 declarations in an empty kernel with 95 generated recursors and rejected a deliberately corrupted proof of `overlap_select`. The [totals](../verification/overlap/totals.json) cover 13,535 complete theorem statements. All 13,469 earlier statements and their dependencies agree with the prior records. The [new inventory](../verification/overlap/inventory.json) lists 66 theorems and their hypotheses. All have empty axiom lists. There are no new source definitions. Lean generated six auxiliary matchers.

The [checker](replay_overlap.py) inspects 24 groups separately. In particular the first equality proves recognition without the family of tables, propagation uses no local decision, and the motion proof uses neither the selected solution nor its recovery theorem. The motion and selection theorems have identical hypotheses. Empty axiom lists leave those explicit hypotheses in place.

To check the saved evidence from the project root run

```sh
python3 -B overlap/replay_overlap.py --inventory
python3 -B overlap/test_evidence.py
```

For a fresh kernel run use the [audited base](../directional/README.md#verification) and the single-worker guard with a 9,536 MiB limit. Run these commands in order.

```sh
python3 -B audit/check_axisread.py
python3 -B overlap/replay_overlap.py
python3 -B overlap/replay_overlap.py --compare
```

The [manuscript index](../verification/determinant-lock/claims.tsv) still includes partial results. The replay checks the Lean statements in the inventory. Equivalence to each external assertion requires a separate comparison.
