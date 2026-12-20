# When must two rows match?

Start with a table of yes or no answers. Suppose we can reconstruct a green cell by passing through an intermediate pair. Could the same intermediate pair stand for two rows that disagree somewhere else?

## One green cell settles a whole row

Fix a probe. Write $H(k,d,o)$ when the name $k$ can use the pair $(d,o)$. Imagine circling each pair that a given name can use. The test for returning a cell is

$$
Q(k,t)\quad\Longleftrightarrow\quad
\exists d,o,z,\quad H(k,d,o)\land H(z,d,o)\land Q(t,z).
$$

In words, some name $z$ shares a circled pair with $k$, and the reversed question $Q(t,z)$ says yes. Both directions matter. Every old yes must come back, and every returned yes must be genuine.

[The equivalence](RHRowMatching.lean#L14) shows that this rule says exactly three things together.

1. **Symmetry.** A green cell has a green mirror.
2. **Coverage.** Every row containing a green cell has a circled pair.
3. **Row agreement.** Two names sharing a circled pair give the same answer in every column.

Here is the proof. A yes at $(k,t)$ supplies a pair for $k$ and a yes at $(t,z)$. The latter supplies a pair for $t$. Now $t$ shares that pair with itself. Using the original yes at $(k,t)$ as the reversed question returns $(t,k)$. This proves symmetry.

Suppose $k$ and $z$ share a pair. Pick any column $a$ where $k$ says yes. Symmetry gives a yes at $(a,k)$. The shared pair now returns a yes at $(z,a)$. Exchange $k$ and $z$ for the reverse implication. The same pair works in every column. Conversely, coverage and symmetry let a name use its own pair to recover every yes. Agreement and symmetry prevent any extra yes.

This argument works on infinite tables. It makes no choice of representative. Two different names can still have identical rows.

## Where this occurs in the datum

For a fixed probe $x$, take $H(k,d,o)$ to mean that $o$ is blank and $(x,k)$ is linked to $(d,o)$. The second link reverses by [active_rev](../profiles/RHActiveLink.lean#L17). That gives exactly the shared-pair equation from the first return equality. [entry_row_match](RHRowMatching.lean#L41) uses no local reading equality. The [earlier cancellation proof](../directional/RHBareProjection.lean#L27) also obtains agreement directly by composing links. The new equivalence isolates which features of the return rule suffice and proves the converse.

The general equivalence works for any $H$. It leaves open why a reproduction principle would require this way of returning entries, or which $H$ should be used.

## A generated pattern can have no match

Add the blank $O$ to the three-name example. Write 1 for yes. Let $R(x,t)$ ask whether rows $x$ and $t$ of $Q$ agree on every column.

| Name | Original row in Q, columns A B C O | Row in R | Matching name in Q |
|---|---|---|---|
| A | 0100 | 1010 | B |
| B | 1010 | 0100 | A or C |
| C | 0100 | 1010 | B |
| O | 0000 | 0001 | None |

The last pattern says yes at O because a row agrees with itself. Every original row says no at O. [The obstruction](RHRowMatching.lean#L74) holds in every nonempty table satisfying entry return. Symmetry turns the blank row into a blank column too.

Even here, $R\star_Q R=Q$ as a table of propositions. At O there is no matching name, so the existential in [ReadThrough](../profiles/RHViews.lean#L31) is false in every column. The missing match produces precisely the original blank row. This four-name example tests that equality in isolation. It fails the full datum. The closed Lean witness separately realizes the obstruction under the full datum.

## What fixes the value of ReadThrough?

Restrict $R$ and $S$ to tables satisfying [SameViews](../profiles/RHViews.lean#L15) with $Q$. Every row and column has a representative by [views_row](../profiles/RHReadingFamily.lean#L24) and its transpose. Different matching names remain interchangeable by [views_equal](../profiles/RHReadingFamily.lean#L29).

For a fixed $R$, consider any proposed reader $E(S,x,y)$. Two laws [are equivalent](RHRowMatching.lean#L58) to giving exactly the ReadThrough answers on these tables.

* At $S=Q$, the reader returns $R$.
* If column $y$ of $S$ is an exact copy of column $t$ of $Q$, the reader gives the same answer to both questions at each $x$.

Indeed, if $R(x,-)=Q(i,-)$ and $S(-,y)=Q(-,t)$, both ways of finding the answer give $R(x,t)=Q(i,t)=S(i,y)$. Only the answers are unique. The characterization uses the same-view domain and both laws. Establishing those requirements from an unspecified evaluation remains open.

## Lean check

[The public theorem](RHRowMatching.lean#L85) has the three original binders of polar_select at 4fe8bb34e. The existing selection supplies the unit. [The closed example](RHRowMatching.lean#L112) uses polar_closed and polar_recover, including the field model's natural-number indexing. The general proofs use the project's existing Lean type theory and logical connectives.

Run from the RH directory with the prepared base and selection build. SELECTION_BUILD can point to another directory containing the same patched selection sources and compiled modules.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B row-matching/test_rows.py
python3 -B row-matching/check_rows.py
~~~

The guard compiles the new file and audit driver. The driver replays dependencies in an empty kernel, checks the public input against polar_select and rejects a corrupted proof. The checker verifies the locked selection ledger and checks for added host dependencies in the general proofs. The finite examples cover the three-name tables with three possible records, the blank extension, and the possible answers to copied questions on the original example.
