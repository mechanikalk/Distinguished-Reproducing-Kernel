# What the table reproduces

[The four definitions](RHViews.lean) import only [Directions](../Directions.lean). The [motion theorem](RHViewsSelection.lean#L60) and [selection theorem](RHViewsSelection.lean#L106) take the same input. The [converse](RHViewsSelection.lean#L80) obtains it again from a normalized solution.

## Two equalities on one relation

A table $Q$ gives a yes or no answer for each ordered pair. A blank $o$ has no contacts. Use (4) to obtain the direction $A_k$ and (5) to compare readings on it.

**The family of tables.** In each direction $k$, collect the complete rows of all points in $A_k$. A row is the predicate it gives on every column. Do this for columns as well by transposing the table. Write $\mathcal V(Q)$ for the tables with exactly these same collections in every direction. Each candidate computes its own directions. No change of names is supplied.

**Reading one table through another.** Match a row of $R$ to a row of $Q$, then use the matched name in $S$.

$$
(R\star S)(x,y)\quad\Longleftrightarrow\quad
\exists i,\ \big(\forall a,\ R(x,a)\leftrightarrow Q(i,a)\big)\ \land\ S(i,y).
$$

For members of $\mathcal V(Q)$ a match always exists. Two matches have identical rows in $S$. This is why repeated names do not introduce a choice.

**Entry return.** Fix a probe $x$. Write $\simeq$ for the link defined below. Require, for every $x,k,t$,

$$
\begin{aligned}
Q(k,t)\quad\Longleftrightarrow\quad
\exists o,d,z,\ &o\text{ blank},\quad (x,k)\simeq(d,o)\simeq(x,z),\quad Q(t,z),\\
 &\big(x\equiv_z o\ \lor\ \exists R\in\mathcal V(Q),\ R(z,x)\big).
\end{aligned}
$$

A [link](RHViews.lean#L21) identifies ordered pairs on every test unchanged by the following simultaneous projection. Take a self-contacting $e$ and a live $f$ silent on $A_e$. When the two inputs agree in direction $f$, read both on a direction $k$ that is not silent on $A_e$. The outputs belong to $A_e$ and agree with their respective inputs in direction $k$. The earlier demand $Q(k,e)$ can be recovered by [changing the name of the direction](RHActiveLink.lean#L30) without changing any readings. Here silence means having no contact anywhere in the indicated direction.

**Family return.** In the presence of a positive entry the second equality is

$$
\mathcal V(Q)=\left\{T\star T\ \middle|\ 
T\in\mathcal V(Q),\quad
\forall S\in\mathcal V(Q),\quad T\star S=S\star T
\right\}.
$$

Equality of tables means equivalence of every entry. This is an exact equality of families. It does not assert that the intermediate $T$ is unique. Together these tests are [equivalent](RHViewsProduct.lean#L134) to the [earlier evaluation](RHViewsForward.lean#L75). The [equivalence](RHViewsProduct.lean#L134) includes the case with no positive entry by conditioning the second equality on a contact. The [existence theorem](RHViewsSelection.lean#L92) supplies a nonempty example without hypotheses.

## Which facts are derived

1. **The two changes of names.** [Column coverage](RHReadingFamily.lean#L46) preserves the directions of the named rows. If row $x$ in $R$ equals row $i$ in $Q$, and column $y$ in $Q$ equals column $j$ in $R$, then
   $Q(x,y)\leftrightarrow R(x,j)\leftrightarrow Q(i,j)$.
   [Lean derives](RHReadingFamily.lean#L83) coverage in both directions and preservation of direction membership. [Every old paired change](RHReadingFamily.lean#L106) arises by these matches, up to repeated names.
2. **Composition and inverses.** Once symmetry is obtained from entry return, table composition is [closed](RHViewsProduct.lean#L28) and [associative](RHViewsProduct.lean#L63), with identity $Q$ and [two-sided inverses](RHViewsSelection.lean#L20). This uses equality on entries throughout. The [simultaneous comparison](RHViewsProduct.lean#L105) follows from the two equalities. Its proof needs only the forward inclusion of family return.
3. **Motion before selection.** [A positive entry yields a unit](RHViewsSelection.lean#L60). At each unit the same second mark supplies a unit displacement and perpendicular output for every point. Displacement preserves and reflects agreement in every direction. Three turns give the inverse of one turn.
4. **Arithmetic and selection.** [Multiplication](RHViewsSelection.lean#L48) uses a table that sends the unit row to the multiplier and the input row to the output. [The value of a cell](RHViewsSelection.lean#L36) is tested in every table in the family. The [cubic](RHViewsSelection.lean#L106) $a=b(1+z)^3$ selects both graphs at the given table and unit. The exponent comparison ranges over the existing power family.
5. **Recovery.** The [reverse proof](RHViewsSelection.lean#L80) starts from a normalized solution. The final membership statement records the recovered equations together with the recording rule. The rule takes a proof of a proposition as input. It does not produce that proof merely by naming the proposition.

## Where the shorter principle stops

[Take the four subsets of a two-element set](RHViewsBoundary.lean#L49), with contact meaning nonempty intersection. Every live row contacts the union. The only table with the same directional readings is $Q$ itself. So the family equality holds, with $Q\star Q=Q$. Point recognition, its exact iteration, and every local alternative of silence or a successful reading on a live row also hold.

The failure occurs when reading a **pair**. As in the [explicit calculation](../checkpoint/README.md#where-the-two-evaluations-disagree), the union and the second singleton project both to $(e,o)$ and to $(e,e)$. The blank and the first singleton have different rows. Entry return would force them to be identical. This example isolates the importance of consistency between simultaneous readings, even after the full family equality has been imposed.

The remaining foundational question is why the original English principle specifies this projection and this rule for reproducing the family. Equivalence to the previous formal test establishes that the accepted tables are unchanged. It leaves that justification open.

## Verification

The [saved inventory](../verification/profiles/inventory.json) gives each declaration, its parameters and its statement. The [totals](../verification/profiles/totals.json) include 52 new theorems and four definitions. All 56 have empty axiom reports. The [joint run](../verification/profiles/replay.txt) replayed 16,491 declarations and 91 additional generated recursors in an empty Lean kernel. It checked 13,186 complete statement recordings and rejected a corrupted selection proof. The 13,134 earlier records and their declaration dependencies agree with the preceding archive.

The motion proof was replayed separately with 1,050 declarations, including 854 theorems. Its dependency check excludes the selected solution, proposition recording and the converse criterion. The family reproduction proof and the four-point obstruction were also replayed separately. The ledger includes all the hypotheses of conditional theorems. These checks concern the stated Lean results. They do not convert the outstanding manuscript comparisons into proofs.

From the extracted package root, verify the inventory and five negative controls without running Lean.

~~~sh
python3 -B profiles/replay.py --inventory
python3 -B profiles/test_evidence.py
~~~

For a fresh kernel replay, run these sequentially. The existing base build can be reused. The guard runs one worker at a time with a 9,536 MiB limit.

~~~sh
python3 -B audit/check_axisread.py
python3 -B profiles/replay.py
python3 -B profiles/replay.py --compare
~~~
