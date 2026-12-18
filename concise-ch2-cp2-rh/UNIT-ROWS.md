# Selection from unit rows

[The selection theorem](unitrow/RHUnitRowClosure.lean#L41) starts with a binary relation $Q$ and requires one positive entry and the two return rules below. It produces at least one unit. **At each unit the same cubic equation fixes both graphs entry by entry.** The proof uses no hypothesis identifying distinct names that have the same contact row. [The existence theorem](unitrow/RHUnitRowClosure.lean#L91) constructs an instance without hypotheses.

## What the two rules test

Use the [directions and agreement](Directions.lean) of equations (4) and (5). A blank $o$ has no contacts. A row is live if it has at least one contact. A unit $k$ satisfies $Q(k,k)$.

**Return a contact in the opposite order.** Use $(x,y)\simeq(u,v)$ for [PairLink](recenter/RHRecenterLink.lean#L21). Two ordered pairs are linked when every predicate invariant under the [joint projections](TRANSPORT.md) at all units agrees on the two pairs. Require for all $x,y,t$

$$
\boxed{
Q(t,y)\ \Longleftrightarrow\
\exists o,a,z,\quad o\ \text{blank},\quad
(x,y)\simeq(a,o)\simeq(x,z),\quad Q(z,t).
}
$$

The order $Q(t,y)$ matters. This is equivalent to [the previous contact rule](RECENTER.md) together with symmetry. [Here is the short argument](unitrow/RHUnitRowReverse.lean#L23). Given $Q(x,y)$, a return supplies some $z$ with $Q(z,x)$. Return this entry from start $x$. It gives $(x,x)\simeq(a,o)$ with $o$ blank. Go back along the same link and use $Q(x,y)$ at the end. The displayed equality gives $Q(y,x)$. This proof uses neither a chosen unit nor a reading of a cell.

**Return the readings of each unit row.** Write $[i,j]=[k,a]$ for [equal comparisons](RHRepeatReading.lean#L19). These are tested with the first component of every paired change. The components are total and onto, preserve direction membership, and together preserve and reflect contacts. A [reading](RHReadingRaw.lean#L18) $R_k(i,j;a)$ means $a\in A_k$, $[i,j]=[k,a]$, and either $a$ is blank or some first component sends $i$ to a point contacting $j$.

For every unit $k$ and every $x$, there must be $u,v$ with $R_k(k,u;u)$ and $R_k(u,k;v)$ such that every paired change sending $(k,x)$ to $(i,j)$ gives, for every $a$,

$$
\boxed{
(a\in A_k\ \land\ [i,j]=[k,a])\quad\Longleftrightarrow\quad R_k(v,u;a).
}
$$

The witnesses are shared by all the comparisons of this cell. This rule involves only cells starting at a unit and their paired images. It contains no comparison between two different units. [Jointly the two rules are equivalent](unitrow/RHUnitRowReverse.lean#L93) to the previous tests on **all** cells at **all** live references. With the one positive entry they [characterize the normalized solutions](unitrow/RHUnitRowCriterion.lean#L62). An empty table passes the two rules vacuously.

## How the restriction to unit rows works

1. **Cover live points.** [Contact return](unitrow/RHUnitRowCover.lean#L22) puts every live point on a unit direction with a live transverse reference. For a pair starting at a blank, project the blank to itself. Cancellation forces the second endpoint to have the same row as the projected name. This is why unit directions suffice.
2. **Compare units.** If two units share a contact, [their diagonal comparisons agree](unitrow/RHUnitRowDiagonal.lean#L38). If a test distinguishes them, they have no shared contact and hence belong to the same direction by (4). The [unit-row comparison on that direction](unitrow/RHUnitRowReading.lean#L67) contradicts the distinction. The proof uses the [local decision of contact](unitrow/RHUnitRowReading.lean#L85), so it needs no general excluded middle.
3. **Read arbitrary cells.** [Silence in two transverse directions](unitrow/RHUnitRowCover.lean#L43) forces the row to be blank. This gives a constructive [blank or live alternative](unitrow/RHUnitRowTotal.lean#L39). A live input is reachable from a unit by a paired change. Any positive test can be [moved to any unit](unitrow/RHUnitRowTotal.lean#L55) by the agreement of diagonal comparisons. The [global reading](unitrow/RHUnitRowTotal.lean#L74) follows.
4. **Recover motion.** The unit-row comparisons also force [commutation on rows](unitrow/RHUnitRowSupply.lean#L60). Now the [older input](unitrow/RHUnitRowSupply.lean#L92) is available. The [forward theorem](unitrow/RHUnitRowCriterion.lean#L21) derives a unit displacement and perpendicular output for every point together with directional preservation. The [stronger theorem](unitrow/RHUnitRowCriterion.lean#L39) gives preservation and reflection for all references and identifies addition.

The [three-point test](audit/test_unitrow_examples.py) has rows $\{0,1\},\{0\},\varnothing$. Only $0$ is a unit. Its row reproduces, but $1$ has no contact in $A_1=\{1,2\}$. The all-cells test fails. The reversed contact rule also fails, so this table does not satisfy the conjunction.

## What is selected

Fix any recovered unit $e$. The [two graph formulas](unitrow/RHUnitRowCubic.lean#L21) use addition as $(o,a)\simeq(x,y)$ for some blank $o$, expressing $a+x=y$. Multiplying $x$ by $a$ uses a first component of a paired change taking $e$ to $a$ and $x$ to the result. A blank multiplier gives a blank result. Neither arithmetic graph is an input.

For a reading $z\in A_e$ of the cell $(y,x)$ the common equation is

$$
S(z,b,a)\quad\Longleftrightarrow\quad a=b(1+z)^3 .
$$

The first graph uses $S(z,1,a)$. The second uses $S(-z,b,1)$, with blank output at the pole where $S(-z,1,0)$ holds. All numbers and signs here abbreviate relations on the state. Lean proves that the two degree parameters in the tested power family must each have the row of $1+1+1$. Each graph is the dual of the other.

[Selection](unitrow/RHUnitRowClosure.lean#L41) applies both to full solutions and to the original observation test. It proves $Q(x,y)\iff\operatorname{Links}(B)(x,y)$ for the second graph $B$. [Reading back](unitrow/RHUnitRowClosure.lean#L23) from either face fixes the same two graphs at that unit. The input rules, the contact identity and the rule for membership are themselves recovered as members.

## Scope

* This is uniqueness of two relational graphs at each unit. A given row may have several names. [Different units](RHActUnit.lean#L59) can give different named graphs. The [archived marked formulation](unitrow/RHUnitRowCriterion.lean#L102) still tracks the choice of presentation and literal uniqueness of names.
* The two rules give a specific mathematical meaning to evaluation. Deriving that evaluation from the sentence $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ alone remains open. Membership recovers the rules in a solution and does not, by itself, establish them for an arbitrary relation.
* No identification with an external complex field or external manifold is used.

## Verification

The [inventory](verification/unitrow/inventory.tsv) records 43 new theorems, five generated match helpers and no new mathematical definitions. Each new theorem has an empty Lean axiom list. The [input report](verification/unitrow/criterion.tsv) lists the definitions used by the two tests. The [dependency audit](audit/check_unitrow.py) checks that the forward motion proof does not use a solution, membership or intrinsic addition. It also checks that the selection theorem avoids the archived datum, distinct names and the existence model.

The [empty-kernel replay](verification/unitrow/totals.json) checked 16,009 declarations with 89 generated recursors, including 12,796 entire theorem statements. It rejected a corrupted existence proof and a wrong inventory translation. The [manuscript comparison](verification/unitrow/claims.tsv) still has 185 mapped assertions among 198, including partial matches and corrections. Thirteen remain unmapped. The replay checks proof terms within Lean’s type theory. Empty axiom lists leave the hypotheses in the theorem statements intact.

Run the saved-evidence and regression checks from the package root.

~~~sh
python3 -B audit/check_unitrow.py --inventory
python3 -B audit/test_unitrow.py
python3 -B audit/test_unitrow_examples.py
~~~

Omit `--inventory` for a fresh single-worker Lean replay with the 9,536 MiB resident memory guard.
