# Branching in the return law

**Every nonblank input on a unit axis allows exactly two different
return tables. Both yield the same composite at every point. At the unit,
those two tables are precisely the incidence tables of the two selected
faces.** A blank input allows only the empty table.

[The general theorem](BranchReturn.lean#L19) starts with the unchanged
[return datum](../polarization/RHPolarSelection.lean#L46) at
`4fe8bb34e`. It applies to every recovered unit. Tables agree when they
agree at each entry. Points agree when they have the same row. These are
the equalities used below.

The proof distinguishes the choices of an intermediate witness from the
different outputs they can produce. The distinction matters for any
attempt to infer a growth rate from branching. **The internal P versus NP
question stays open.** No cost law or complexity class is postulated.

## Why the same table occurs twice

The last return equation asks for a single table $T$ that works for all
comparison tables $S$ with the same views. At a unit $e$, an axis input
$x$ and an axis test $t$, it requires

$$
S(x,t) \longleftrightarrow (T \star (S \star T))(e,t).
$$

Here $\star$ is the datum's [whole-row return](../profiles/RHViews.lean#L31).
What happens to a different row $i$, or a test outside the axis? Can two
choices of $T$ give different answers there?

1. [The two view conditions](BranchScale.lean#L18) constrain entire rows
   and columns simultaneously. Matching the unit row of $T$ to a row
   $a$ of $Q$ forces the matching row for every $i$ to be $ai$.
2. [A single positive entry](BranchScale.lean#L33) $T(i,t)$ measures
   $b=\langle i,t\rangle$, where the brackets denote the recovered
   pairing. The proof derives $ab=e$, and $T(u,v)$ holds exactly when
   $\langle u,v\rangle=b$. Two tables with the same views as $Q$
   that share one positive entry agree everywhere.
3. [The double use of the table](BranchSquare.lean#L20) gives
   $(T\star(S\star T))(i,t)=S(a^2i,t)$ in the sense of equivalent
   entries. Testing only the original local equation at $S=Q$ forces
   $a^2=x$. Conversely that equation suffices for every $S$.
4. [The two alternatives](BranchAlternatives.lean#L57) have actions
   $a$ and $-a$. Both occur, their tables differ, and every other
   proposed table passing the original test agrees with one of them.
   For each $i$ there is a single row $j=xi$ that works for **all**
   return tables, intervening tables and tests. The empty case is proved
   separately before any cancellation.
5. [At the unit](BranchUnit.lean#L31) the local return test itself
   recognizes exactly the two faces through their contact relations.
   They differ on $(e,e)$ and both return $S$ unchanged for every
   same-view $S$. No face is assigned a complexity class.

## Identifying a row and identifying a table

The views fix more than a list of positive entries. For a candidate
row of $Q$ tested **only** by individual contacts, one positive test
always admits a wrong row. Any two positive tests having distinct rows
determine the whole match. Such a pair exists on every nonblank row.
One shared positive entry fixes a **whole table** if both
tables obey both view conditions. The competing row for the first test
cannot be used to build a competing same-view table. The proofs also
show that all blank rows match exactly the origins.

Write $x\sim y$ for agreement on every comparison. All uniqueness below
uses this equality. Take a table $R$ with the same views as $Q$. The
intermediate name $v$ in [ReadThrough](../profiles/RHViews.lean#L31)
must satisfy $R(x,i)\leftrightarrow Q(v,i)$ for every $i$. Given two
contacts $R(x,s)$ and $R(x,t)$ with $s\not\sim t$, the proof gives

$$
\bigl[\forall i,\ R(x,i)\leftrightarrow Q(v,i)\bigr]
\quad\Longleftrightarrow\quad Q(s,v)\land Q(t,v).
$$

The right side is the shared-contact relation already used in
[the direction test](../Directions.lean#L8). Here is what changes with the
two rows being tested.

| Joint observation | Forced consequence |
| --- | --- |
| A repeated row | It still allows the original contacts. At the unit an entire transverse coordinate is free. |
| Two different rows with a common contact | Exactly one witness row survives. Any further collection of required contacts can only keep or remove it. |
| No common contact | The common reading constructed below is blank. Even two inhabited rows can give this case. |

The [examples](BranchCoordinates.lean#L48) realize all three at the same
unit. [The second contact](BranchMatch.lean#L19) is obtained by adding a
perpendicular vector of the same nonzero squared length. The candidate
row changes while the old positive entry survives. The same argument
with the roles exchanged gives a wrong candidate for every proposed
single positive test.

## What the paired faces force

Write $[x,t]$ for the pairing recovered from the solution. Seek a point
$p$ where the two inputs agree and which reproduces **every** reading they
share. For each pair $x,y$ the [proof](BranchPin.lean#L34) constructs
such a point. [Uniqueness](BranchPin.lean#L55) follows by comparing any
two candidates at one another. Exchanging the inputs preserves both
requirements. The invariant is therefore a row independent of their order.

Put $a=[p,p]$. When $p$ is blank no common contact can have reading one.
Otherwise [normalization](BranchNormal.lean#L21) constructs $v$ satisfying
$av=p$. Both inputs have contact with $v$. The equation selects a row
even when the contact alone allows several. For the row match above,
apply this construction to $s,t$. It gives the intermediate row used
for every later reading, independent of the original pair chosen.

The [two faces](BranchFaces.lean#L19) share their unit row and disagree
at the entry $(e,e)$. Agreement of a column of $L$ at $v$ with a column
of $K$ at $u$ for **every** input is equivalent to $v+u=0$. Thus the
witness on the other face is forced up to its row. Two successive
whole-row readings through $K$ recover $Q$. On both faces, the
[additional contacts theorem](BranchCommon.lean#L18) quantifies over
any collection of further rows, without an enumeration or size bound.

The same [return operation](BranchThrough.lean#L24) on arbitrary tables
with the same views admits one inverse table working simultaneously
for all rows. Every name of the matched row gives identical later
readings. In particular, following whole-row matches cannot multiply
the number of distinguishable intermediate rows.

## Relation to the complexity question

[Determining Algorithmic Complexity, sections 2–5](../../papers/determining-algorithmic-complexity/tex/main.tex#L113)
motivates asking which support a verification needs, how the witness is
obtained, and what changes on moving between supports. The direction
test, the return through a row and the paired readings make these
questions precise here. The proof compares the same witnesses throughout.
It uses no machine, input-length convention, branching factor, entropy
functional, polynomial bound or identification of either face with a
complexity class.

The next unresolved inference is from **identification** of a matching
row to **cost of obtaining** the needed readings and carrying out the
construction under composition. The first open choice is how the
existing comparisons distinguish the cost of these transitions. A
derivation would have to constrain that cost by return and show which
witness tasks it covers. A difference in growth would need an obstruction
surviving the column correspondence and alternative ways of constructing
the witness. Counting different names of a single row cannot provide it.
The relation between the internal coordinates and external geometric
or computational models remains separate.

## Verification

The 13 files add 32 theorems and no mathematical definitions. The
general proof has 3,297 declarations, exactly the 3,266 in the locked
selection plus 31 named theorems. The [closed example](BranchReturn.lean#L130)
adds the last theorem. It has no arguments and uses the existing model
via `polar_closed`. That model inherits Lean natural numbers. The separate
general replay uses neither the model nor those numbers. Neither proof
adds a Lean axiom or imports Mathlib. The original datum and proof still
use the inherited logical rules listed in the ledger.

See the [premise ledger](DERIVATION.md), [complete statements](../verification/complexity/premises.md)
and [replay](../verification/complexity/replay.txt). From the package root
run the following with the [prepared predecessor](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B complexity/check_complexity.py
python3 -B complexity/test_complexity.py
python3 -B complexity/check_complexity.py --replay
```

The last command builds the 78 files in a temporary directory under the
shared single-worker guard with both memory limits set to 9,536 MiB.
It checks the compiler and predecessor proof data, uses the original
direct-cycle patch on the temporary copies and replays the result at
trust level zero. The comparison rejects a corrupted proof.
