# From one observed row to every direction

[The motion theorem](RHPencilSelection.lean#L21) and [kernel selection](RHPencilSelection.lean#L57) use the same restricted test. For each unit direction the test examines its live rows and **one common reference row**. Neither a unit nor a perpendicular reference is given. The test [accepts exactly the same relations](RHPencilReturn.lean#L151) as the previous formulation, hence also the [December 17 criterion](../checkpoint/DECEMBER-17.md).

There is a second result about a weaker starting point. [The two entry equations](#what-the-entry-equations-already-give) already recover the whole family of comparisons, the meaning of zero and one, multiplication by scalars with contacts, square roots and inverses. [The remaining question](#the-remaining-question) for general selection involves one reference and the diagonal.

## The test used for selection

Begin with the contact table $Q$. Write $x\sim i$ for equality of their rows. Use [directions and agreement](../Directions.lean#L8) as in (4) and (5). A row is live if it has a contact. A blank row has no contact. A unit is a point $k$ with $Q(k,k)$.

The [projection equality](../overlap/README.md#starting-with-the-contact-table) is unchanged. Every entry is reproduced via pairs linked by simultaneous projection. For all $x,k,t$ require

$$
Q(k,t)\iff\exists o,d,z,\quad o\text{ blank},\quad
(x,k)\simeq(d,o)\simeq(x,z),\quad Q(t,z).
$$

Use [the same family $\mathcal V(Q)$](../profiles/RHViews.lean#L10) of tables with the same complete row and column readings in every direction. The product $R\star S$ at $(x,y)$ matches row $x$ of $R$ to a row of $Q$ and reads $S$ there at column $y$.

Require some contact $Q(i,j)$. For each unit $k$, consider just the live rows $x$ satisfying

$$
x\sim i\quad\lor\quad x\in A_k .
$$

For each tested pair either $x$ is silent on $A_k$ or a single $T\in\mathcal V(Q)$ satisfies the following condition for every $S\in\mathcal V(Q)$.

$$
\exists a\in A_k,\qquad S(x,a)\land
        (T\star(S\star T))(k,a).
$$

The column can depend on $S$. The test does not specify the two motions, their effects on directional agreement, a frame, or the cubic. It does specify an evaluation and a disjunction. The quantifier over $i,j$ is internal. Once it holds for one row, [any row can be used](RHPencilReturn.lean#L171) subject to the same contact requirement.

### How a single row suffices

1. For a live row on its own axis [silence is impossible](RHPencilReturn.lean#L25). The projection equality supplies a covering unit, and a shared contact transports the reference to that unit's direction. Thus the positive return rule holds on all live axes. The test on $i$ [transfers to a unit](RHPencilReturn.lean#L57) covering $i$.
2. Any two points, one of them live, [agree in some unit direction](RHPencilCommon.lean#L41). At the input of a simultaneous projection they already agree in a live direction. The two outputs are silent on the perpendicular direction. Applying the link invariant to a pair ending at a blank supplies a direction for the original points.
3. Let $e$ be the unit covering $i$ and take its [derived perpendicular](../overlap/RHOverlapPolar.lean#L56) $f$. Testing $e$ against the preceding direction either exhibits a contact of $x$ or [proves $x$ silent on $A_f$](RHPencilCommon.lean#L70). A point silent on $A_e$ can therefore be classified. This argument works before classifying all rows.
4. To see how $f$ reads a direction where $e$ has a contact at $z$, [subtract $e$ from $z$](RHPencilOne.lean#L88). The difference is silent on $A_e$. It is either blank, so $z\sim e$, or live on $A_f$. In the latter case [reconstruct $z$ from two readings](RHPencilOne.lean#L64). Cancellation gives the contact for $f$. If $e$ missed the direction altogether, [it was the polar direction](RHPencilOne.lean#L51).
5. The two rows now [classify every row](RHPencilCommon.lean#L81). [Interpolation](RHPencilInterpolate.lean#L136) subtracts a point on the polar of the direction being tested, keeping the transverse reading fixed. The difference lies on the reference axis. Reconstructing the two readings and cancelling the subtraction [settles every direction](RHPencilOne.lean#L113).

[The forward proof](RHPencilReturn.lean#L106) now gives the earlier test. In particular the [motion proof](RHPencilSelection.lean#L21) derives unit displacement, a perpendicular output for every point, preservation and reflection of directional agreement and the three-turn inverse before using a solution. [Both graphs](RHPencilSelection.lean#L57) are unique entry by entry for the normalized solution at each unit and come from the same equation $a=b(1+z)^3$. [A normalized solution recovers the restricted test](RHPencilSelection.lean#L36), and [a closed example](RHPencilSelection.lean#L94) records it within the solution.

## What the entry equations already give

Retain a contact and the projection equality. In the [weaker input](../overlap/README.md#entry-by-entry-return), the other equality returns individual entries. For $Q(k,k)$, $x\in A_k$, $S\in\mathcal V(Q)$ and any column $a$,

$$
S(x,a)\iff\exists T\in\mathcal V(Q), b,\quad
 Q(x,b)\land (T\star T)(k,b)\land(T\star(S\star T))(k,a).
$$

The same formula occurs in [the previous theorem](../overlap/RHOverlapSelection.lean#L116) and [the new arithmetic theorem](RHPencilSelection.lean#L112). These proofs require no decision of the presence of a contact on a direction.

* Two admissible comparison tables [sharing one positive cell](RHPencilPin.lean#L92) agree everywhere. Every admissible table [is a square](RHPencilFamily.lean#L37) of a table commuting with all the others. Square roots need not be unique.
* At a unit $e$ use exactly the scalar relation from the selected cubic. Write $V_e(x,y,z)$ for $z\in A_e$ and $R(y,x)\leftrightarrow R(e,z)$ for every $R\in\mathcal V(Q)$. A value [is unique up to row equality](RHPencilValues.lean#L108) and [exists at any cell seen by some comparison](RHPencilValues.lean#L52).
* [One](RHPencilValues.lean#L65) recovers the input exactly, $Q(y,x)\leftrightarrow V_e(x,y,e)$. [Zero](RHPencilValues.lean#L76) is the value at cells missed by all the tables. These two equivalences hold without assuming every cell has a represented value.
* A scalar $a\in A_e$ with a contact [acts on every point](RHPencilProduct.lean#L39) with a unique output row. There is a scalar $b$ with $ab=ba=e$, and $ax=y$ if and only if $by=x$. Such factors [commute and compose](RHPencilProduct.lean#L67), their product again has a contact and [each has a square root](RHPencilProduct.lean#L96). These are relations on the original points. No field instance is supplied.

## The remaining question

For **one** unit $e$ and each unit $k$ write

$$
P_e(k)\iff\exists R\in\mathcal V(Q),\quad R(k,e).
$$

Under just the two entry equations and a contact, [Lean proves](RHPencilSelection.lean#L150)

$$
\text{a normalized solution exists on }Q
\iff\exists e,\quad Q(e,e)\land
\forall k,\ Q(k,k)\Rightarrow\big(P_e(k)\lor\neg P_e(k)\big).
$$

Equivalently, [each such comparison must have a value](RHPencilSelection.lean#L166) witnessed as blank or as a scalar with a contact. This is a proposition in Lean. It does not give a program that searches an infinite table. A general derivation from the weaker entry equations remains open. [One unconditional instance](RHPencilSelection.lean#L185) proves and records the disjunction and both entry equations. It establishes existence for a table. It cannot discharge a universal implication about arbitrary tables.

The short English principle still leaves open why these evaluations are forced. All the results above concern internal relations and the normalized solution criterion.

## Verification

The [empty-kernel replay](../verification/pencil/replay.txt) checked 17,041 declarations with 95 additional generated recursors. It rejected a corrupted selection proof. The [totals](../verification/pencil/totals.json) include 13,599 complete theorem statements recorded under the solution rule. Every one of the 13,535 earlier statements and its dependencies was retained. The [64 new theorems](../verification/pencil/inventory.json) have empty axiom lists. No new source definitions were introduced. Lean generated nine auxiliary matchers.

The [new hypothesis list](../verification/pencil/hypotheses.tsv) and the [complete compressed list](../verification/pencil/theorems.tsv.gz) give each theorem's type alongside its outer proposition binders. The latter list contains 46,084 binder occurrences across 13,599 theorems. Repeated uses count separately, conjunctions can occupy one binder, and a local implication may introduce a binder. The count is neither a count of distinct mathematical postulates nor a count of Lean axioms. A theorem recorded with hypotheses still states an implication with those hypotheses.

The [checker](replay_pencil.py) inspects 33 separate proof groups. The arithmetic proof uses 88 theorems. The checker excludes later classification lemmas from that group. The motion proof uses 932 theorems and is checked for dependence on selection, solution recording or reverse recovery. The scalar formulas in the earlier selection theorem are compared with those in the new arithmetic proofs. [Eleven negative controls](test_evidence.py) exercise these checks.

For the saved evidence run these commands from the package root.

```sh
python3 -B pencil/replay_pencil.py --inventory
python3 -B pencil/test_evidence.py
```

A fresh run uses [the audited base](../directional/README.md#verification) and one guarded worker with a 9,536 MiB limit. The first command can be omitted if the audited base is current.

```sh
python3 -B audit/check_axisread.py
python3 -B pencil/replay_pencil.py
python3 -B pencil/replay_pencil.py --compare
```

This checks the named Lean declarations in the replay. The [manuscript index](../verification/determinant-lock/claims.tsv) remains a separate comparison. Its mappings include partial results, with assertions 174 and 302 still unmapped.
