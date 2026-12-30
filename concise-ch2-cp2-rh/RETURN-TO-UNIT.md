# What follows from returning to the unit?

The [Lean criterion](inward/RHInwardCriterion.lean#L46) starts with a relation $Q$ on points and a reference $e$ that contacts itself. It is equivalent to having a solution at that mark. The [version for the archived datum](inward/RHInwardDatum.lean#L40) additionally handles the two presentations and the names of points on the reference axis.

## A return to one point gives a return on the whole table

Use [directions and agreement](Directions.lean#L8) from (4) and (5). A blank row has no contacts. Other rows are live. Write $C_a(x,u)$ for the [path comparison](incidence/RHIncidencePath.lean#L17) with reference $e$ and candidate destination $a$. It checks direction membership and two shared tests, with a separate clause for blanks. These are formulas on points. The [derivation of the paths](POINT-COMPARISONS.md) explains how they work.

For two candidate destinations $a,b$, test the following.

* At every point, both $C_a$ and $C_b$ have an output.
* If $C_a(x,u)$ and $C_b(y,v)$, then $Q(x,y)$ implies $Q(u,v)$.

[The unit test](inward/RHInwardTests.lean#L17) asks that for each live $x\in A_e$ there be such a pair and a point $u$ with

$$
x \xrightarrow{C_a} u \xrightarrow{C_a} e.
$$

The pair can depend on $x$. Both steps use the same comparison. Formally the test gives a disjunction, either the row is blank or it has this return.

**The [reverse implication](inward/RHInwardEvery.lean#L21) now follows.** Assuming symmetry, $Q(e,e)$ and this unit test, every pair passing the two forward tests is onto in both slots and satisfies

$$
C_a(x,u)\land C_b(y,v)\quad\Longrightarrow\quad
\bigl(Q(x,y)\iff Q(u,v)\bigr).
$$

This holds even for a pair never used in witnessing the unit test. The proof precedes the point law, local step, motion, scalar arithmetic and cubic selection.

1. Two names in the same direction sharing a test have equal rows. A forward comparison fixing the reference row must therefore fix a shared test and then the next row. Repeating this proves [both slots fix all rows](inward/RHInwardFix.lean#L47).
2. Consider a pair whose first slot sends some point to $e$. Apply the unit test to its image of $e$. Composing with this return fixes $e$, hence every row. Using the preimage of $e$ gives [the other order of composition](inward/RHInwardInverse.lean#L21). This proves full coverage and the reverse contact implication for this pair.
3. For an arbitrary pair, the two-step return from its image of $e$ has a final step landing at $e$. Step 2 therefore applies to that return. Undoing it supplies the missing preimage of $e$ for the original pair.

There is a [more general motion theorem](inward/RHInwardDirection.lean#L50). Suppose not every point belongs to $A_e$. For arbitrary total relations $H,G$, require only that memberships in directions and positive contacts pass forward. Their outputs agree with the computed paths up to equality of rows. They reflect contacts, and allowing every name for an output row makes each relation onto. With duplicate names a relation can omit one name while hitting another for the same row. The [noncollapse condition](inward/RHInwardDirection.lean#L21) follows from the local tests.

## What remains in the criterion

In addition to symmetry, self-contact at $e$ and the unit test, the following comparisons remain.

1. **Detecting a blank.** For a live $k$, take $x\in A_k$ and any blank $o$. If the cells $(k,x)$ and $(k,o)$ [read alike](incidence/RHIncidenceTests.lean#L25), then $x$ is blank.
2. **Availability.** At some self-contacting $f$, every point has both a [local displacement output](RHLocalUnit.lean#L53) and a [perpendicular output](incidence/RHIncidenceTests.lean#L30). These use the same $f$.
3. **Agreement under displacement.** For $Q(k,e)$, $a\in A_e$ and $x\equiv_k a$, all outputs of the local step on $x$ agree in direction $k$ with all outputs on $a$.

One perpendicular answer at $e$ and availability of the local step [supply the blank](incidence/RHIncidenceBlank.lean#L21). The first comparison then implies the [boxed point law](inward/RHInwardBlank.lean#L40). It also [rules out a blank perpendicular answer for a live input on the second axis](inward/RHInwardReflect.lean#L41). The [proof of the solution](inward/RHInwardCriterion.lean#L21) uses these implications. The old two-step test at $f$ follows together with the tests at every diagonal contact. The converse proof of blank detection uses a solution. Whether the boxed law by itself supplies that comparison remains a separate question.

## Why the check must reach beyond the marks

[Lean checks this example](inward/RHInwardFour.lean#L21) on the four subsets of a two-element set. Contact means nonempty intersection. Let $o$ be the empty set, $e,f$ the singletons and $d$ their union.

| $Q$ | $o$ | $e$ | $f$ | $d$ |
|---|---|---|---|---|
| $o$ | 0 | 0 | 0 | 0 |
| $e$ | 0 | 1 | 0 | 1 |
| $f$ | 0 | 0 | 1 | 1 |
| $d$ | 0 | 1 | 1 | 1 |

Both direction returns, blank detection, point recognition, displacement availability and forward agreement hold. The perpendicular test accepts $e\mapsto f$, $f\mapsto e$ and $o\mapsto o$. At $d$, perpendicularity forces a blank output because $d$ contacts every live point. Yet the comparison at $f,e$ requires this output to contact $e$, since $Q(f,d)$. There is no solution at any mark.

This example tests a specific weakening. It leaves open whether a different expression of exact reproduction could force all remaining comparisons together.

## Selection, membership and verification

[Selection](inward/RHInwardClosure.lean#L57) recovers arithmetic, the two cubic tables, their exact return and the archived input. [Reading the solution back](inward/RHInwardClosure.lean#L22) at the relation obtained from its second table proves the normalized tests, the motion result and the membership rule inside the same solution. The [existence proof](inward/RHInwardClosure.lean#L109) has no free inputs. Membership uses a proof of the proposition being recorded. It does not discharge an assumption merely by naming it.

The empty kernel accepted 14,923 declarations, including 11,820 theorem statements. The new layer adds 34 theorems. The forward-to-reverse proof uses 77 declarations, and the general motion result uses 107. These counts include dependencies. No Mathlib constant, axiom declaration or admitted proof is in the replay. A theorem with proof parameters still has those hypotheses. The wider index of manuscript claims has 33 unmapped entries.

The [audit](audit/check_inward.py) checks the new point formulas against the declarations accepted by the empty kernel. It excludes the earlier return and direction predicates from the new input grammar. Of the three new definitions, only the two [point tests](inward/RHInwardTests.lean) can occur in the input. The third describes intermediate relations used by the proof. The audit also checks the dependency graphs for the early inverse and motion results.

Run `python3 -B audit/check_inward.py` from the package root for serial replay. Add `--inventory` to verify the [saved totals](verification/inward/totals.json) and [proof inputs](verification/inward/inventory.tsv) without starting Lean. Run `python3 -B audit/test_inward.py` for the regression checks.
