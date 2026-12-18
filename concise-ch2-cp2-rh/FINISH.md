# What the motion proof uses

The [earlier proof](SAMPLE.md) still recovers a datum with a specified evaluation rule. Its archived definition includes a shift and turn. In the new [equivalent presentation](finish/RHFinishCriterion.lean#L85), **the three motion properties are conclusions**. The seven tests characterize normalized solutions. The marked version also checks which face was presented and whether the first-axis names are unique. Deriving the evaluation rule from the short principle of exact equality remains open.

## What is being compared

Keep the first six [cell and point tests](REREAD.md). They are cell return, iterated point return, reciprocal perpendicularity, order of the readings at the unit, a disjoint pair of live rows and a common direction of agreement for every pair. The seventh condition can be stated entirely as agreement of completed comparisons.

Write $[i,j]=[u,v]$ when the two [cells match](RHRepeatReading.lean#L19). This compares the contact answers after every paired change of the first arguments. Under cell return it is [equivalent to equality of the full sets of reported values](reread/RHRereadCell.lean). Write $x\equiv_f y$ for agreement on the direction $A_f$.

Take $f$ silent on $A_e$, a joint contact $d$ of $e,f$, and any $k,p,q$ contacting $e$. Take $t,s$ on $A_f$. Suppose

$$
x\equiv_f y,\qquad p\equiv_f t,\qquad q\equiv_f s.
$$

The [last comparison](finish/RHFinishCriterion.lean#L20) is

$$
[d,t]=[e,x],\quad [d,p]=[e,y],\quad [d,s]=[k,x]
\quad\Longrightarrow\quad [k,y]=[d,q].
$$

Both routes have already been evaluated. The first reads $x$ at $e$, passes through $t,p$ and reads $y$ at $k$. The second reads $x$ at $k$ and passes through $s,q$. Only equality of the final cells is required. The formula has no existential requirement for another evaluation. The comparison still restricts how cells may fit together. Ordinary reflexivity of equality cannot identify those two cells.

## Where existence comes from

[The weaker contact test](finish/RHFinishStep.lean#L24) uses only the case of a blank second reading. The [proof](finish/RHFinishMatch.lean#L49) specializes the comparison to the same intermediate point in both orders and inspects the identity test on the final cells.

1. [A live row cannot be invisible from both axes.](finish/RHFinishSilent.lean#L83) A first use of the restricted test identifies a row over the unit that is silent on the second axis. A second use would give incompatible contact answers for the blank and a live row.
2. [Two prescribed axis readings can be realized together.](finish/RHFinishCross.lean#L49) For live inputs, take their internal contacts and a direction where those contacts agree. A blank reading there would make the direction invisible from both axes. A positive one gives the required point. Blank inputs are handled directly.
3. [Build the displacement.](finish/RHFinishOutput.lean#L58) Read the input on both axes. Use the joint contact to update its first reading, then realize this reading together with its original second reading. This works at every joint contact of every live perpendicular reference.
4. [Construct both missing terminal readings.](finish/RHFinishOutput.lean#L80) Reuse the second coordinate on one side and project onto the other axis on the other side. The [comparison proof](finish/RHFinishCompare.lean#L39) accounts for different representatives, including a reference silent on the second axis. This proves [equivalence to the older two-way law](finish/RHFinishStep.lean#L101) without using order at the unit.

## Which part uses order at the unit?

| Inputs | Conclusions |
|---|---|
| Tests 1, 2, 3, 5, 6 and the restricted last test | A live perpendicular direction, joint contacts, arbitrary pairs of readings and a displacement for each input |
| Tests 1, 2, 3, 5, 6 and the full last comparison | The preceding results and [normalization of live directions](finish/RHFinishInputs.lean#L22) |
| All seven | A self-contacting perpendicular reference with perpendicular outputs and preservation of agreement, together with [displacements on those same marks](finish/RHFinishInputs.lean#L127) |

With the other six tests fixed, [order at the unit is equivalent to the three remaining properties jointly](finish/RHFinishCriterion.lean#L109). Here preservation in the local proof compares $x$ with a first-axis input $a$ at a reference $k$ contacting $e$. [Selection](finish/RHFinishClosure.lean#L53) gives the full frame law, both tables and their uniqueness up to entrywise agreement with the marked checks in force. [Recovery](finish/RHFinishClosure.lean#L20) returns the tests on the partner contacts as a member of the solution. This proves an implication and its converse. It leaves the first six tests and the final comparison visible.

## Why the distinction matters

The [19-point table](REREAD-EXAMPLES.md) passes the first six tests and the restricted final test. Every input has an output at every joint contact. Still, for $e=k=1$, $f=4$ and $d=7$, input $3$ has exactly two possible displacements, $0$ and $2$. They disagree at $e$. In the comparison above take $x=3$, $y=0$, $p=10$, $q=13$, $t=s=6$. The three antecedent matches hold, while $[1,0]$ and $[7,13]$ differ. The only self-contacting perpendicular reference is $4$, and the turn has no output at $1$. This [finite test](audit/test_finish_examples.py) runs outside Lean. The table fails the full criterion and makes no claim about the intended geometry.

## Verification

The [inventory](verification/finish/inventory.tsv) adds 31 theorem statements and one generated match helper. All 31 theorem proofs have empty axiom lists. The [normalized comparison](verification/finish/criterion.tsv) expands to nine definitions. The marked input expands to fifteen. The cell tests still quantify over relations internally. No new mathematical definitions or Mathlib imports enter this step.

The [joint replay](verification/finish/totals.json) checked 15,792 declarations, including 12,602 theorem statements, in an empty kernel with 89 generated recursors. It rejected a corrupted existence proof and an incorrect inventory translation. The [historical index](verification/finish/claims.tsv) still has 182 internal comparisons among 198 named assertions, including partial correspondences, and 16 unmapped assertions.

Run from the separate package root.

~~~sh
python3 -B audit/check_finish.py --inventory
python3 -B audit/test_finish.py
python3 -B audit/test_finish_examples.py
~~~

Omit the inventory flag for a kernel replay with a single Lean worker and a 9,536 MiB resident memory limit.
