# What the original grid scan already determines

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** [bye_direct](BYeDirect.lean#L66) takes the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). It obtains the same two selected faces for the entire comparison, proves [BYeCore](BYeDirect.lean#L22), then records that conclusion by the existing membership rule. [bye_return](BYeReturn.lean#L27) includes the previous development. [bye_model](BYeModel.lean#L21) supplies a closed instance of the combined theorem.

## What can be removed?

The [earlier experiment](../bsd-probe-return/README.md) changed a grid by inserting marks. The first output of the existing [CountRead](../number-theory/CountDivisorRead.lean#L17) at intermediate steps already supplies the point tests needed for independence. No list of proposed removals, modified coefficient or extra spacing is needed.

The family of short equations, line rule and growth question belong to the statement of the problem. Exact return has not been shown to single out that question. The new comparison of position sums below is exploratory. It changes neither the equation nor either side of the original equality.

Fix the selected faces, a whole pair $A,B$ and its nonzero [mask](../bsd-general/BUMask.lean#L18) $h$. At any retained prime $p$, the view with first image $p$ is [unique on every entry](../bsd-views/BViRead.lean#L34). Its return gives $m=p^2$. The original [BBHit](../bsd-block/BBSection.lean#L44) evaluates the two faces on their common section. Write $c(t),s(t)$ for the count and sum of the hit positions through cell $t$. The existing numbering is $t=1+a+pb$ for residue coordinates $a,b$.

[bye_scan](BYeScan.lean#L21) and [bye_step](BYeScan.lean#L39) prove existence, uniqueness up to row agreement and the two possible increments for any adjacent scans.

| Cell at $t$ | $c(t)-c(t-1)$ | $s(t)-s(t-1)$ |
| --- | ---: | ---: |
| Hit | 1 | $t$ |
| Miss | 0 | 0 |

* [bye_rise](BYeRise.lean#L26) needs only whether the counts differ. [bye_point](BYeWindow.lean#L26) recovers membership for every rational pair in the specified box at a [sufficiently wide prime](../bsd-cell-return/BCeWide.lean#L22). A pair is tested at its own reduced cell. [bye_window](BYeWindow.lean#L45) uses the same grid for every line calculation within the box.
* [bye_span](BYeSpan.lean#L30) fixes the radius before the prime. It supplies an eligible prime and returned view in the reverse argument. [bye_rank](BYeSpan.lean#L48) recovers exactly the original independence predicate from those counts **with the existing line and strict recovery rules**. The test includes every new position over the fixed previous family, a further new position and failure of recovery in reverse. [bye_core](BYeDirect.lean#L39) transports a specified chain and all prospective next steps. Different finite recoveries can need different radii. One fixed finite grid does not certify every absence of recovery.
* In [BUCount](../bsd-general/BUCount.lean#L17) the **last** count enters the coefficient. For $G=D^i\mathrm{BUCoeff}(A,B,h)$ and its unmodified double total $T_G$, [bye_end](BYeEnd.lean#L23) proves
  $$
  \Delta^2 T_G(p)=v \quad\Longleftrightarrow\quad c(p^2)+v=p+i.
  $$
  [BYeGrid](BYeGrid.lean#L23) keeps the full prefix scan and this last equation together. No second output is added to the prime recurrence.

## A restriction from one free step

Take a live $z$ free over the old closed family $C$. [bye_pins](BYePins.lean#L23) takes two strict descents inside this enlargement. It gives $x$ in the span of $C,z$ and $u$ in the span of $C,x$, both outside $C$, with $x$ unrecoverable from $C,u$. These are two abscissas inside **one** free step. They are fixed before the divisor depth, precision or prime. Each admits a nonzero ordinate.

Outside a finite set of primes, the two signs in each of these columns occupy different cells. Their ordinate representatives sum to $p$. The previous indices are $a+pb$ and $a+p(p-b)$, with sum $2a+p^2$. [bye_half](BYeHigh.lean#L28) and [bye_column](BYeColumn.lean#L27) give a hit $t$ with $2(t-1)\ge p^2$ in each column. The choice of sign may depend on the prime. The columns are distinct at the same prime.

Compare the two adjacent position sums at each of the two hits. Let the competing whole coefficients $E,J$ also be in the [signed range](../bsd-grids/BGdRange.lean#L21), meaning twice each magnitude is strictly less than $p$. They can be supplied after the prime and both indices. For every count $k$ with $4k\le p^2$, [bye_match](BYeMatch.lean#L37) proves

$$
\text{all four position sums agree within } k
\quad\Longleftrightarrow\quad A\sim E\ \land\ B\sim J.
$$

A missed hit changes the discrepancy by $t>2k$, contradicting the two bounds [before and after the hit](BYeClose.lean#L42). Two common hits in distinct columns give the coefficient agreements by [subtraction in the grid](../bsd-grids/BGdPair.lean#L57) and the signed range. Conversely agreement gives identical scans. [bye_compare](BYeCompare.lean#L38) recovers the mask and original coefficient. If one second difference also agrees at this prime, the depths agree and all double totals, attainable closed families and answers to each of the two tests agree across presentations.

[bye_joint](BYeJoint.lean#L45) allows a tolerance supplied by the actual signed total. For each fixed depth and positive $d$, outside a common finite exclusion, the comparison works with
$$
k=d\,|T_G(p)-T_G(p-1)|.
$$
The [change](BYeChange.lean#L23) is the magnitude of the first sum. The [quarter bound](BYeChange.lean#L44) uses [bcv_first](../bsd-collisions/BCvFirst.lean) at magnification $4d$. The exclusion may depend on $d$ and the layer. Neither a bound on $T_G$ itself nor the existence of another independent step is assumed.

## A finite check of what the last count forgets

At $p=37$ on $y^2=x^3+8$, take $(1,3)$ and the other intersection of its tangent, $(-7/4,13/8)$. The higher sign in each column gives indices 1260 and 1285. Compare with $y^2=x^3+14$.

| Constant | At 1259 | At 1260 | At 1284 | At 1285 | Final count | Final position sum |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 13085 | 14345 | 15614 | 16899 | 27 | 16899 |
| 14 | 12974 | 12974 | 12974 | 12974 | 27 | 16899 |

Across the 1,369 coefficient pairs in range, only $(0,8)$ agrees within 342 at all four prefixes. The nearest different pair has maximum error 972. The [finite calculation](../verification/bsd-grid-prefix/readings.txt) also checks the second differences at five depths. These examples make no claims about independence of those positions or equality of terminal readings across primes. No sample is used in Lean.

## Where the comparison still stops

The prefix test keeps positions and the original strict line closure. The last count controls a second difference. The bound on the first difference holds at **every** depth. [BOThin](../bsd-order/BOThin.lean#L20) needs $d|T_G(n)|\le n^2$ for each positive $d$ at **all** sufficiently late endpoints. [BViRead](../bsd-views/BViRead.lean#L23) gives the equivalent test at successive returns of one view. At its first return $n=p^2$ the comparison square is $p^4$. The $p^2/4$ tolerance in the position sums concerns different quantities.

In particular the two equivalences in [BYeCompare](BYeCompare.lean#L22) transfer independence between presentations and fading between presentations. Neither implies the other by this argument. The remaining [one-step criterion](../bsd-general/BUClaim.lean#L37) needs fading at zero and both directions between a free enlargement and fading of the next divisor row. The zero case already matters on curves where no free step has been supplied.

## Checking the earlier uses of marks

The [dependency review](../verification/bsd-grid-prefix/review.txt) follows both definitions and proof bodies. The statement of [BYeCore](BYeDirect.lean#L22) contains no mark, deletion or moving-prime reading even after expanding definitions. The proof of [bye_span](BYeSpan.lean#L30) is also independent of these constructions. Some reused proofs have a larger dependency graph.

* [bzk_start](../bsd-finite-span/BZkBox.lean#L31) applies [bce_cover](../bsd-cell-return/BCeCover.lean#L20) to the empty list to get a bound on $A,B$.
* [be_column_box](../bsd-omission/BEColumnKeep.lean#L40) uses [bv_first](../bsd-removal/BVTally.lean#L31) for the unchanged grid with no marks.
* [bgd_same](../bsd-grids/BGdSame.lean#L42) takes the first component of [biv_exact](../bsd-inversion/BIvMatch.lean#L59) for equality of the totals. Other components of that older theorem refer to marked readings. It requires no such reading as an input.

The [signature search](../verification/bsd-grid-prefix/review.txt#L17) found 44 declarations using matching depth names for independence and fading on the original coefficient. The only literal direct equivalence was the definition of the question, [BUClaim](../bsd-general/BUClaim.lean#L20). Matching binder names alone need not refer to the same witness. The [proof dependency paths](../verification/bsd-grid-prefix/review.txt#L8306) separately check the involvement of marks.

A separate search of the local Lean files beyond the indexed sources found the [marks example](../bsd-remainders/marks/BMkReturn.lean#L21). It supplies two different choices at a first pass, with no general fading result. Literal searches can miss aliases or compositions.

## Verification

[Guarded build](../verification/bsd-grid-prefix/build.txt) · [Empty-kernel replay](../verification/bsd-grid-prefix/replay.txt) · [Inventory](../verification/bsd-grid-prefix/summary.json) · [Inventory check](../verification/bsd-grid-prefix/inventory.txt) · [Datum lock and predecessor checks](../verification/bsd-grid-prefix/audit.txt) · [Tests](../verification/bsd-grid-prefix/tests.txt)

The new package contains 25 theorems and 11 definitions in 17 Lean modules. The guard discarded one output after writing it and successfully recompiled that module. Two empty-kernel replays produced identical inventories. Each checked both locked inputs, replayed 12,635 declarations and rejected a deliberately corrupted proof. The general proof includes 7,585 theorem statements. The concrete model is separate. An initial Python inventory check looked for the membership rule under the wrong namespace. The corrected check uses its full name and passed on the original replay as well as the fresh one. All 18 package tests passed.

Reproduce the checks from the project root with the shared guard available.

```sh
python3 -B bsd-grid-prefix/check_grid_prefix.py --build
python3 -B bsd-grid-prefix/replay_checked.py
python3 -B bsd-grid-prefix/check_grid_prefix.py --inventory
python3 -B bsd-grid-prefix/review_grid_prefix.py
python3 -B bsd-grid-prefix/test_grid_prefix.py -v
```
