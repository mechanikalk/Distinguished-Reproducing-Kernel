# Which choices can change the two readings?

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** On the growth side we can eliminate the choice of prime and cell. On the independence side we can fix a single point with two simultaneously growing residues. The new proofs use the original count, its index sum, and the signed totals for the same equation. The original definition of fading still reads only the coefficient and its totals.

[bor_return](BOrReturn.lean#L84) has the input of [polar_select](../polarization/RHPolarSelection.lean#L46). Read [BOrResult](BOrReturn.lean#L24) for the full conclusion. It includes [BRmResult](../bsd-remainders/BRmReturn.lean#L26) and then quantifies over every allowed equation, mask and depth. [bor_model](BOrModel.lean#L21) instantiates the result. The two new definitions are the record of an observation and the statement of the result.

## What the existing conjunctions already fix

The two tests start with the same [cubic difference](../bsd-general/BUGrid.lean#L18). Fix the selected solution, the equation, its mask, the normalized coefficient $F$ and a depth $i$. The choice to ask about line closure and the square bound comes from [BUClaim](../bsd-general/BUClaim.lean#L20). The existence of the selected solution does not by itself assert this comparison.

| Joint condition | What follows for the same candidate | What still needs proof |
| --- | --- | --- |
| [BIvJoint](../bsd-inversion/BIvJoint.lean#L24), [BGdSame](../bsd-grids/BGdSame.lean#L25) | All normalized prime edges fix the coefficient. A prime output fixes depth. Two suitable cells fix a competing equation in range. At matching depth the totals agree and each rank test survives the change of presentation. | Identifying two presentations leaves a comparison of two predicates on the one presentation. |
| [BLCompare](../bsd-affine/BLCompare.lean#L22), [BGdPath](../bsd-grids/BGdPath.lean#L21) | The remaining count fixes the length of a list when it fits the given row. [BLRealize](../bsd-affine/BLMark.lean#L50) requires a selection. Each step tests freedom over the *updated* span. | A tally fitting that length must still yield some selection satisfying the step condition. The [two marks example](../bsd-remainders/marks/BMkCompare.lean) distinguishes a specified mark from existence of a selection. |
| [BBLayer](../bsd-block/BBLayer.lean#L33), [BSpTest](../bsd-spacing/BSpTest.lean#L22) | A positive independent length gives [BBGrowth](../bsd-block/BBGrowth.lean#L20) at every layer. Marked columns exist. | Growth of individual weights on indices avoiding a fixed product is different from the [two-sided bound on the total](../bsd-block/BBMiddle.lean#L19). In [BSpMarked](../bsd-spacing/BSpSame.lean#L62) later fading is an input to the second clause. |
| [BCnSample](../bsd-center/BCnSample.lean#L37), [BExChecks](../bsd-excursion/BExChecks.lean#L22) | The sample theorem relates fading to tests on a restricted set of endpoints. One direction supplies compatible lists of many lengths. | The sample gives an equivalence with the bound on those endpoints. Proving that bound is still necessary. A list lying in one span may have many entries but only one independent direction. |

The [review of the replayed declarations](../verification/bsd-ordinates/review.txt) finds 119 statements or definitions that reach both `BUIndependent` and `BOThin`. Following definitions until no smaller declaration still contains both leaves eight definitions and four theorems. [bcn_pick](../bsd-center/BCnMark.lean#L57) and [bsp_pick](../bsd-spacing/BSpSame.lean#L80) start from independence and supply marked columns. [bcn_sample](../bsd-center/BCnSample.lean#L43) supplies comparisons to the same growth question. [bex_checks](../bsd-excursion/BExChecks.lean#L40) compares **depth one** with lists and tests at all positive depths. None asserts the required bound. In this inventory all ten theorem types mentioning `BUBSD` directly put it on one side of an equivalence. This checks what has been stated. It cannot rule out a new proof using existing lemmas.

In particular, the definition of [BUCount](../bsd-general/BUCount.lean#L17) obtains the two outputs of `CountRead` together. It adds the unit to the **count**. [BULocal](../bsd-general/BULocal.lean#L21) passes that result to the prime column. The index sum is available as evidence about a deletion, but inserting it into the coefficient would change the question.

## What is forced at one remaining cell

Use $G=D^iF$, where $D$ is the original divisor sum, and fix a list of $i$ earlier marks. At a retained prime $p$ write the cell number as $t=1+a+pc$, with $0\le a,c<p$. Set $n=t-1$. [BOrLoss](BOrLoss.lean#L22) keeps all of the following together.

* The cell belongs to the actual remaining grid. Removing it reduces the count by one and the index sum by $t$.
* If the original remaining count was $l$, then $l+G(p)=p$ and $(l-1)+DG(p)=p$. Both readings come from second differences of the corresponding double totals at this same prime.

[bor_loss](BOrLoss.lean#L37) proves these facts at each remaining hit on a column satisfying the earlier list calculation. It does not require the hit to lift to a rational point.

**No missing ordinates.** [bor_supply](BOrSupply.lean#L22) finds a retained prime above any bound with a hit at any prescribed nonnegative ordinate $c$. Write $g=B-c^2$. Take a sufficiently large positive common multiple $l$ covering the mask and all small divisors. Put $x=lg$ and $v=x^2+A$ for nonzero $x$, with $v=1$ for zero $x$. Then
$$x^3+Ax+B-c^2=g(1+lv).$$
The [choice of size](BOrFactor.lean#L47) ensures $v>0$. A prime divisor of $1+lv$ misses $l$. Reducing $x$ at this prime gives the cell. For each sufficiently large $c$, [bor_avoid](BOrAvoid.lean#L37) excludes a finite set of primes outside which no earlier mark can have ordinate $c$. [bor_access](BOrAccess.lean#L24) therefore gives a remaining observation at arbitrarily large primes. The earlier list stays fixed. The finite exception can depend on $c$.

## A fixed direction, read with both signs

[bor_direction](BOrDirection.lean#L22) starts with independence at $i+1$. The [relative descent](../bsd-poles/BPoRelative.lean) picks a free extension on the same equation. The [clearing calculation](../bsd-poles/BPoTangentScale.lean) makes $b^3y^2$ odd with $b$ even. Thus $y$ cannot be integral. Fix the point $(x,y)$, its opposite $(x,-y)$, and the earlier selection **before** varying the bound or the prime.

For any positive clearing $d$ with $dy$ integral, [bor_proportion](BOrRange.lean#L19) forces $p\le 2dc$ for a count representative $c$ of $y$ outside a finite prime exception. Otherwise $dc$ and $dy$ would coincide in the signed comparison range, making $y$ integral. Apply this to both signs. [bor_pair](BOrPair.lean#L24) puts the two observations in the same column with ordinates $c,r$ satisfying $c+r=p$. Both clear any fixed cutoff together. The two deletions are alternatives from the same earlier grid. Their index losses differ and their count losses coincide. The reverse implication in `bor_direction` uses the retained `BUFree` condition explicitly.

## What one passing hit forces

For an actual layer $H$ of $F$ write
$$
 P_H(c)=\sum_{j=1}^c H(j),\qquad T_H(c)=\sum_{j=1}^c P_H(j),\qquad
 A_p(H;n)=\sum_{1\le pj\le n}(n+1-pj)H(j).
$$
[bor_balance](BOrBalance.lean#L21) and [bor_window](BOrScale.lean#L21) give, for $n=pc+a$ and $c>0$,
$$
 A_p(H;n)+(p-a-1)P_H(c)=pT_H(c),\qquad (pc)^2\le n^2\le4(pc)^2.
$$
[bcv_first](../bsd-collisions/BCvFirst.lean#L69) already gives $P_H(c)=o(c^2)$ at every actual depth. Hence the adjustment in the first identity is uniformly small compared with $pc^2$.

[bor_criterion](BOrCriterion.lean#L24) proves the equivalence of these statements, with the same $H$ throughout.

1. The original coefficient fades at the depth of $H$.
2. For each positive $k$ and every sufficiently large $c$ there exists **one** remaining observation with $k p |A_p(H;n)|\le n^2$. The prime and column may depend on $c$ and $k$.
3. For each positive $k$ and every sufficiently large $c$ the inequality holds for **all** positive spacings $p$ and all remainders $a<p$, even without a grid hit.

[Forward](BOrForward.lean#L22) uses the two bounds at $2k$. [Backward](BOrBackward.lean#L23) uses one observation at $8k$ and the first sum bound at $2k$. The prime cancels. The claim concerns the full tail with its quantifiers, so the tests can still differ on a single finite grid. The public result uses the empty list at every depth, then also the actual earlier list for $H=DG$.

[bor_bare](BOrBare.lean#L22) proves $k|A_p(H;n)|\le n^2$ unconditionally at all sufficiently late observed ordinates. The needed extra factor is **$p$**. Substituting $kp$ for $k$ in the unconditional result would allow the cutoff to depend on the very prime that has to exceed $c$.

## Concrete check

On $y^2=x^3+5x$ the signs of $(1/4,9/8)$ at $p=11$ give the following two readings from the empty list. The initial grid has 11 hits and index sum 686. Here $H=DF$.

| $c$ | $t$ | count left | index sum left | $A_p(H;t-1)$ |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 37 | 10 | 649 | 45 |
| 8 | 92 | 10 | 594 | 340 |

Both pass the unweighted comparison at $k=3$ and fail the weighted one there. At $p=17$, $c=1$ and $k=4$, the weighted test passes in column 2 and fails in column 13. [readings.py](readings.py) checks these finite examples, 30 prime constructions and 610 remaining cells at four layers. Finite failures say nothing about eventual fading.

## Open implications

[bu_step](../bsd-general/BUClaim.lean#L37) isolates the two obligations. Prove the bound at depth zero for every nonsingular equation. Then, for each $G=D^iF$, show that some independent extension exists exactly when $DG$ passes the weighted test. A fixed point supplies complementary residues at late primes. This does not yet give the estimate at each large ordinate. Conversely, a passing observation may vary with the ordinate. Recovering a single free extension still requires a proof.

## Verification

From the compact-dual directory run

```sh
python3 -B bsd-ordinates/check_ordinates.py --build
python3 -B bsd-ordinates/check_ordinates.py --replay
python3 -B bsd-ordinates/check_ordinates.py --inventory
python3 -B bsd-ordinates/test_ordinates.py -v
python3 -B bsd-ordinates/review_ordinates.py
python3 -B bsd-ordinates/readings.py
```

The [fresh replay](../verification/bsd-ordinates/replay.txt) checked 8,229 theorem statements. The [inventory](../verification/bsd-ordinates/summary.json) gives 7,207 declarations and 5,788 theorems for the general result. The guard discarded 23 outputs after a process stop and retried those compilations successfully. The general proof uses no `Nat`. The concrete model is separate. The inventory records inherited Lean logic and the remaining reliance on the kernel.

The first two commands use the shared Lean guard. The [review script](review_ordinates.py) follows definition bodies, theorem statements and proof dependencies separately. A shared dependency locates a comparison to read. It does not prove an implication.
