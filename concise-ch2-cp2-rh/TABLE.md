# Three tests on one table

The [forward theorem](table/RHTableSplit.lean#L139) derives a unit displacement and a perpendicular output for each point at the same reference $f$. It proves that displacement preserves agreement between $x$ and a marked-axis representative $a$ for every $k$ contacting $e$. The [marked selection theorem](table/RHTableClosure.lean#L50) gives the full frame with both kernels.

The distinction that matters is where the proof starts.

| Starting point | What follows |
|---|---|
| Equality of the comparison rule before and after evaluation | Exact preservation once evaluation is specified. Deriving the particular evaluation below remains open. |
| [Directions and agreement](Directions.lean), together with the boxed point law | Recognition of a row by its own direction and reading. The finite example below distinguishes this from motion. |
| The three tests below on one relation $Q$ with mark $e$ | [Exactly the normalized solutions](table/RHTableCriterion.lean#L20). Both directions are proved. |
| The same tests on the normalized face, with presentation and naming checks | [Exactly the archived datum](table/RHTableCriterion.lean#L76) after quantifying over the mark. |

The archived definition includes motion. The [previous seven tests](FINISH.md) already recover it. This proof starts one step earlier. It changes the description of the input while proving that the class of normalized solutions is unchanged.

## What the three tests say

A row is live if it has a contact. Write $x\equiv_k y$ for agreement on the direction $A_k$ of equation (4). Write $[x,y]=[s,t]$ when applying any allowed paired change to the first inputs gives equal contact answers against $y$ and $t$. The [paired changes](RHRepeatReading.lean#L10) are total, onto relations preserving direction membership, with the two components jointly preserving and reflecting contact. A [reading](RHReadingRaw.lean#L18) $R_k(x,y;a)$ means $a\in A_k$, $[x,y]=[k,a]$, and either $a$ has a blank row or some allowed first component detects a contact against $y$ from $x$.

1. **Return at every live reference and at the mark.** Given $k,x,y$ with $k=e$ or $k$ live, there are names $u,v$ with $R_k(k,u;u)$ and $R_k(u,k;v)$. They recover $Q(y,x)\iff R_e(v,u;e)$. For every paired change sending $x,y$ to $i,j$ and every $a$, the same $u,v$ satisfy
   $$
   (a\in A_k\ \land\ [i,j]=[k,a])\ \Longleftrightarrow\ R_k(v,u;a).
   $$
   The quantifiers over changes matter. Equality of an unspecified rule alone does not provide these names.
2. **Common direction.** For every $x,y$ there is a row $k$ with at least one contact and at least one missing contact such that $x\equiv_k y$.
3. **Rectangle comparison.** Let $f$ be live and silent on $A_e$, and let $d,k$ contact $e$. Suppose $t\equiv_f p$, $s\equiv_f q$, $x\equiv_f y$, $t\equiv_e s$ and $p\equiv_e q$. If $[d,t]=[e,x]$ and $[d,s]=[k,x]$, then
   $$
   [d,p]=[e,y]\ \Longleftrightarrow\ [d,q]=[k,y].
   $$

## Where the old inputs went

* [Return alone](table/RHTableReturn.lean#L86) is equivalent to the old first four tests. In particular a point on a live direction [returns its own name](table/RHTableOwn.lean#L46) under any allowed paired change. The [recovery proof](table/RHTableOwn.lean#L103) derives iterated point return, reciprocal perpendicularity and the order law at the unit.
* [A missing contact gives a blank](table/RHTableVisible.lean#L29) using return and common agreement. Taking a common direction of the mark and the blank supplies a live perpendicular reference. The [rectangle argument](table/RHTableSplit.lean#L23) finds a live row missing its own diagonal, either that reference or a row contacting both references. This [gives disjoint live rows](table/RHTableSplit.lean#L57).
* [Restricting the rectangle](table/RHTableSplit.lean#L76) gives the earlier composition test. [All seven tests](table/RHTableSplit.lean#L106) are now available before any use of the old motion theorem. Conversely, [in a solution](table/RHTableRectangle.lean#L22) one slide realizes both edges and preserves the comparison. This last argument is used only in the reverse direction.

For a marked input, the theorem also checks the presented face and uniqueness of names on the first axis. [Selection](table/RHTableClosure.lean#L50) identifies both kernels entry by entry for that input. [Membership](table/RHTableClosure.lean#L20) recovers the three tests on the partner contacts. [Existence](table/RHTableClosure.lean#L107) uses the earlier constructed model. These results leave open why the short principle alone should force all three tests for an arbitrary state.

## Finite checks

The [direct evaluator](audit/test_table_examples.py) enumerates all paired changes for symmetric tables with distinct rows. Surjectivity of the other component forces each component to be single-valued, since two images would have identical rows. The finite checks run outside Lean.

| Example | Return | Common direction | Rectangle |
|---|---|---|---|
| Six points with asymmetric perpendicularity | Fails | Passes | Passes |
| Ten points from the clique extension | Passes | Fails | Passes |
| Six points without disjoint live rows | Passes | Passes | Fails |
| Nineteen points | Passes | Passes | Fails |

The [19-point example](REREAD-EXAMPLES.md) satisfies $x\sim k\iff x\in A_k\land x\equiv_k k$. At $e=1$, all six self-contacting candidates for $f$ fail to supply a perpendicular output somewhere. The only self-contacting candidate silent on $A_e$ is $4$. Every input has a displacement there, but $3$ admits both $0$ and $2$, which disagree at $e$. This tests the weaker input. The example is excluded by the rectangle law.

## Verification

The [inventory](verification/table/inventory.tsv) adds 32 theorems and no mathematical definitions. The proof input column lists outer proposition binders, including anonymous implications in conclusions. All 32 have empty Lean axiom lists. The [hypotheses](verification/table/criterion.tsv) expand to seven named definitions for the return test, eight for all three tests, and fourteen with the marked presentation. They quantify over paired relations. These counts measure vocabulary, not logical strength.

The [joint replay](verification/table/totals.json) checked 15,824 declarations including 12,634 theorem statements in an empty kernel with 89 generated recursors. It rejected a corrupted existence proof and an incorrect inventory translation. The dependency check excludes the solution, frame and existence model from the derivation of the three motion properties. The [historical comparison](verification/table/claims.tsv) remains at 182 of 198 named assertions, including partial correspondences, with 16 unmapped. Neither the replay nor membership closes those 16 claims.

From the separate package root, run

~~~sh
python3 -B audit/check_table.py --inventory
python3 -B audit/test_table.py
python3 -B audit/test_table_examples.py
~~~

Omit `--inventory` for a new kernel replay. The checker runs a single guarded Lean worker with a 9,536 MiB resident memory limit.
