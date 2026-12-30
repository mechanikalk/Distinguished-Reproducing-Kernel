# What the return at the unit supplies

**The earlier result still holds.** The [archived proof](SAMPLE.md) specified how a table was reconstructed. The December 17 [local proof](recovery/RHRecoveryTests.lean#L65) also specified tests. In its second test set $y=x$. Agreement with oneself supplies a displacement, and the rest of the test constrains the outputs. In its third test set $k=x$. A perpendicular test output is then required. These are mathematical requirements even when a theorem has no axiom dependencies.

The [new equivalence](pivot/RHPivotCriterion.lean#L22) uses only points and their contacts on its input side. The [motion theorem](pivot/RHPivotInputs.lean#L94) gives a unit displacement and a perpendicular output at every point. It proves agreement preservation for comparisons of $x$ and $a\in A_e$ at $k$ with $Q(k,e)$. Full preservation by the recovered shift is recorded in the [frame result](pivot/RHPivotClosure.lean#L55). The shorter English statement still leaves open which evaluation is required. Preserving every existing comparison under a transformation alone does not force the unit step, as the example below shows.

## What changed

Write $Q(x,t)$ for an occupied entry of a table. A live row has at least one such entry. Write $x\sim y$ for identical rows. Two rows are disjoint if they have no occupied column in common. The direction $A_k$ and agreement $x\equiv_k y$ come from [equations (4) and (5)](Directions.lean).

The [preceding criterion](single/RHSingleCriterion.lean#L21) asked for a step at every ordered pair of disjoint live rows and tested two possible outputs against two directions. We replace that clause with two separate tests. The first involves no paths. The second uses the same endpoint $e$ in every instance.

| Normalized test | Requirement |
|---|---|
| 1. Nontriviality | Some two live rows are disjoint. |
| 2. Symmetry | $Q(x,t)$ implies $Q(t,x)$. |
| 3. Recognition | $x\sim k$ exactly when $x\in A_k$ and $x\equiv_k k$. |
| 4. Reading | For each $k,x$, row $x$ hits $A_k$ or agrees there with some blank row. |
| **5. Transfer of a column** | If live rows $x,y$ are disjoint and $Q(x,t)$, then some $r$ with $Q(y,r)$ belongs to every direction containing $t$. |
| **6. Return at the unit** | For each live $y$ disjoint from $e$, some $a$ satisfies $P_{a,e}(y,a)$. For the same $a$, any two outputs of $P_{a,e}$ at the same input have identical rows. |
| 7. Exchange | For two paths based at $e$ taking $e$ to their respective parameters, whenever one order ends at $e$, every output of the other order contacts $e$. |
| 8. Common reading | Any two rows agree at some live reference. |
| 9. Two orders of reading | At all prescribed contacts, the two compositions of the [intersection reading](diagonal/RHDiagCross.lean#L21) have exactly the same outputs. |

Here $P_{a,e}(x,u)$ is the [two-contact path formula](incidence/RHIncidencePath.lean#L17). It compares two routes through the table while retaining the directions of their points and tests. Clause 6 does not ask that a path have an output everywhere. Its uniqueness check does range over every input. Clause 5 continues to range over **all** disjoint live pairs. Neither check is a new definition of the datum.

## Which implications are proved first

1. [Transfer a column twice](pivot/RHPivotColumns.lean#L41), using symmetry to reverse the incidence. The resulting contact is pinned to the destination row. Thus aligned live points have the same direction.
2. **Omit clause 6.** The [other eight tests](pivot/RHPivotInputs.lean#L23) force $Q(e,e)$, a live point missing its diagonal, a blank and a connection of any two live points through at most two shared contacts. This gives path coverage. They also [force a live $y$ disjoint from the unit](pivot/RHPivotSize.lean#L41), so clause 6 has a real instance.
3. **Use clause 6.** The [middle point has a third live row](pivot/RHPivotSize.lean#L64), disjoint from both $e$ and $y$. This uses the single path, symmetry and the indicated live disjoint pair. It does not need output uniqueness. With uniqueness, [the comparison can be applied twice](pivot/RHPivotUnit.lean#L57) to send $y$ to the row of $e$.
4. [Propagate that same comparison](pivot/RHPivotSpread.lean#L23) across a shared contact. Two applications suffice to reach every live reference. Use the intervening point as the new reference to [recover the previous two-input comparison](pivot/RHPivotSpread.lean#L56). The [motion theorem](pivot/RHPivotInputs.lean#L94) now applies.
5. In the other direction, the earlier tests give [column transfer](pivot/RHPivotColumns.lean#L62) and [the unit step](pivot/RHPivotUnit.lean#L23). This proves equivalence of the combined requirements. Counting the clauses gives no measure of their logical strength.

The [marked form](pivot/RHPivotCriterion.lean#L68) retains the presentation and naming checks. [Selection](pivot/RHPivotClosure.lean#L55) gives the two graphs up to entrywise agreement, internal addition and multiplication, and the archived frame. The [fold](pivot/RHPivotClosure.lean#L21) records the normalized tests on the partner's contacts. [Existence](pivot/RHPivotClosure.lean#L122) supplies a model. Recording a proved test in that model leaves the question of forcing it on an arbitrary input.

## A quarter-turn can preserve the table and still miss the unit step

Consider the nine points of $\mathbb F_3^2$ with $Q(x,t)$ defined by $x\cdot t=1$ modulo three. Mark $e=(1,0)$ and take $y=-e$. The rotation $R(a,b)=(-b,a)$ has order four, $R^2=-I$, and $Q(Rx,Rt)$ agrees with $Q(x,t)$ for **every** entry. In fact $R$ preserves the full dot product, including its scale. Relative to that product the reflection $S(a,b)=(a,-b)$ is self-adjoint and $R$ is skew-adjoint. They satisfy $S^2=I$ and $SR=-RS$. These statements concern operators on this finite plane. They do not assert the stronger internal return conditions for a selected pair.

For any nonzero $k$ the direction is $\{0,k,-k\}$. Independent rows share a contact by solving two independent linear equations. Opposite rows cannot share a contact. Every nonzero point has nonzero squared length, so a live row hits its own direction. Agreement at live $k$ is equality of the two dot products with $k$. Thus recognition holds. The origin supplies blank readings. Any two points agree perpendicular to their difference. Opposite rows carry contacts by $t\mapsto -t$.

For live $a$ on the unit direction write $a=\lambda e$. A shared contact forces the new test to be $\lambda^{-1}$ times the old one and forces its incident output to be $\lambda$ times the input. This persists at the second contact. The paths based at the unit therefore commute, which gives exchange. For the cross reading, a silent $f$ contacting $d$ lies on the other axis, and $k$ contacting $e$ has first coordinate one. The first output coordinate is the sum of the two scalar input coordinates whenever the reading exists. If $k=e$ the second coordinate input to that sum must be zero. At $d$ every sum occurs. Both orders consequently agree, including on the restricted domain.

But $A_e$ has only two live rows, $e$ and $-e$. The [third-row theorem](pivot/RHPivotSize.lean#L84) excludes this table. Explicitly, $a=e$ gives the identity path and $a=-e$ gives negation. Neither takes $y$ to $a$. Equivalently, a scalar solution $a=\lambda e$ would require $\lambda^2=-1$ in $\mathbb F_3$. The quarter-turn takes $e$ **out of** its direction. This example tests the stated equality, rotation and eight other clauses. It makes no claim about a stronger specified self-evaluation.

The [finite checks](audit/test_pivot_examples.py) run independently of Lean. They test all 81 dot products, both adjoint identities, all candidate paths and all 378 cross-reading comparisons at this mark. The earlier 16-point table tests the converse omission. At mark 10 its unit step is vacuous and the other seven unchanged clauses hold, but the occupied column 11 at row 1 cannot be transferred to row 2. Thus deleting either replacement test while keeping the other eight permits additional tables.

## Audit

The [inventory](verification/pivot/inventory.tsv) records the proof inputs of each new theorem. The [criterion inventory](verification/pivot/criterion.tsv) follows the six definitions in normalized hypotheses and the ten in marked hypotheses. The [replay report](verification/pivot/totals.json) covers 15,656 declarations, including 12,471 theorem statements, plus 89 generated recursors. Replay in an empty kernel rejected a corrupted existence proof and an incorrect inventory translation. All 27 additional theorems report no axiom dependencies. Their statements retain the listed hypotheses. No new definition or Mathlib import was added. The [historical comparison](verification/pivot/claims.tsv) retains 182 of 198 assertions with some internal correspondence, including partial comparisons. Sixteen remain unmapped.

Run from the package root.

~~~sh
python3 -B audit/check_pivot.py --inventory
python3 -B audit/test_pivot.py
python3 -B audit/test_pivot_examples.py
~~~

Omit the inventory flag for a fresh replay. The checker permits one Lean process and stops it at 9,536 MiB resident memory.
