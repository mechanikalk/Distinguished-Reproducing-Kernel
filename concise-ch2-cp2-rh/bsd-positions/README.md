# What two positions force on the same grid

**[The full internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.** [bpt_single](BPtSingle.lean#L24) identifies a loss of information. At any positive depth $l$, one independent direction already supplies simultaneous comparisons at $2^l-1$ affine positions and the signed reading $pl$ on the very same prime grid. This includes all the comparisons in the last part of [bpt_cube](BPtCube.lean#L23). A history of strict enlargements and the growth of the original totals remain separate questions.

The [public statement](BPtReturn.lean#L25) retains the [preceding result](../bsd-negative/BNgReturn.lean#L21) on the same solution. [bpt_return](BPtReturn.lean#L132) takes the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). The proof constructs the result before invoking the membership rule. [bpt_model](BPtModel.lean#L21) instantiates that theorem on the existing concrete tower.

## Where could a choice enter?

* [bu_mask](../bsd-general/BUMask.lean#L25) supplies the mask, its uniqueness up to row agreement and the prime two. The theorem uses this two in all comparisons.
* [BUCount](../bsd-general/BUCount.lean#L17) reads the count and sum of hit indices in one scan. [bu_count](../bsd-general/BUCount.lean#L43) uses the count component of uniqueness. [BULocal](../bsd-general/BULocal.lean#L21) uses the count plus one. Nothing in that definition lets us tune the coefficient by choosing a different position sum.
* [BUReading](../bsd-general/BUReading.lean#L20) fixes the prime values and total rows at every depth. The prime identity is $N_p+G_i(p)=1+p+i$ at retained primes. The total rows agree precisely when the depths agree. Equality of two rows is stronger than both satisfying the same eventual bound.
* A different freedom arises in a proof that chooses an available cell separately at each prime. [bpt_access](BPtAccess.lean#L22) proves that at every sufficiently late lower ordinate there is a pair of deletions beyond **any** requested prime cutoff. This already holds for the empty list on every nonsingular equation. A rational pair fixed before the primes is a substantive restriction.

## A fixed pair

Take a retained grid, with a single list of earlier marks $F$ and layer $G$. At column $a$ the opposite ordinates $c,r$ satisfy $c+r=p$. Write $t=1+a+pc$ and $u=1+a+pr$ with $t\le u$. Each [deletion](../bsd-ordinates/BOrLoss.lean#L22) records the two counts, position sums and consecutive layer jumps. The [gap](BPtGap.lean#L21) measures $d$ by $t+pd=u$.

[The exact identity](BPtGap.lean#L41) gives $2c+d=p$. [bpt_sums](BPtSums.lean#L21) shows that deleting $t$ or deleting $u$ from the **same** earlier set leaves equal counts, while the sum after deleting $t$ exceeds the other sum by $pd$. This is an equality of the two actual readings.

[The oriented difference](BPtMark.lean#L21) is $q=d$ if the lower cell represents $-y$ and $q=-d$ if it represents $y$. [bpt_residue](BPtMark.lean#L49) proves that $q$ represents $2y$ at the prime. [BPtSeen](BPtMark.lean#L30) fixes rational $x,y$, the opposite sign and a positive width factor before any comparison. For each rational $v$ clearable by an odd multiplier and each lower cutoff, the marked pair must occur with $p\le kd$ and distinguish $q$ from $v$ [outside a finite prime exception](../bsd-removal/BVOutside.lean#L20). The exception may depend on $v$ and the cutoff.

For every actual layer and corresponding list [bpt_same](BPtFresh.lean#L77) proves the equivalence

$$
\mathrm{Seen}(x,y)\ \Longleftrightarrow\
\mathrm{Point}(x,y)\ \land\ \mathrm{PoleAtTwo}(x)\ \land\ \mathrm{Fresh}(F,x).
$$

The cleared cubic error forces point membership. [bpt_pole](BPtPole.lean#L22) identifies the pole at two with the impossibility of clearing $2y$ by an odd multiplier. In ordinary rational coordinates this says that the reduced denominator of $x$ is even. [bpt_both and bpt_fresh](BPtFresh.lean#L22) use both surviving positions. If the same abscissa had already appeared then its old ordinate would be one of the two signs. One of the required cells would already be gone. Conversely the pole gives a nonintegral difference with a fixed width bound, and separation of distinct rational rows gives all the required comparisons.

For $y^2=x^3+8$ take $(-7/4,13/8)$. The [finite readings](../verification/bsd-positions/readings.txt) give

| Prime | Lower ordinate | Positions | Remaining sums | $d$ | $q$ |
|---:|---:|---:|---:|---:|---:|
| 11 | 3 | 35, 90 | 634, 579 | 5 | −5 |
| 31 | 10 | 317, 658 | 15528, 15187 | 11 | 11 |

At 11 the difference is $55=11\cdot5$. The off-curve candidate with ordinate $13/8+11$ gives the same positions there but fails at 17. At 13 the original signs coincide. These examples check both orientations and the need for exceptional primes. [BPoEight](../bsd-poles/BPoEight.lean#L32) supplies the pole on this cubic. [BClPair](../bsd-cancellation/BClPair.lean#L38) also exhibits a dependent point with zero ordinate that passes two older mark tests alongside a free point. Its doubled ordinate is zero, which one clears by multiplying by one. The fixed position test therefore excludes it.

## Independence and multiplicity

[At depth one](BPtStep.lean#L47), existence of a single pair passing the fixed test on the original row with no earlier marks is equivalent to independence. For subsequent steps [BUFree](../bsd-general/BUSpan.lean#L41) also requires a strict descent for **every** new position in the enlarged span. Absence from a finite list alone cannot supply that implication. [bpt_rank](BPtRank.lean#L20) obtains list and span from one history. [bpt_room](BPtRoom.lean#L34) gives one pair simultaneously over each specified finite interval inside a strict descent. The pair may change with the interval and prime cutoff. It is fixed throughout the comparisons in its own test.

[bpt_cube](BPtCube.lean#L23) starts with a chain at depth $l=i+1$ and the corresponding layer. It obtains one signed cube $V$ with $2^l-1$ affine corners and one earlier list $F$. Each corner passes the test relative to $F$ exactly when its abscissa is fresh in $F$. At the same time, for every odd-clearable comparison and lower cutoff, **one prime grid works for all corners** outside a finite exception. [bpt_corners](BPtCorners.lean#L26) joins the exceptions over the actual cube. Each corner uses the original row and empty list for this simultaneous comparison.

The very same prime also satisfies [BInGrid](../bsd-intersections/BInGrid.lean#L38). At $2^i$ the signed reading is $pl$, forcing the multiplicity $l$ uniquely. At $2^l$ the other reading fixes the original prime coefficient. [BInRead](../bsd-intersections/BInRead.lean#L22) describes the difference of the two divisor passes involved. That difference and the original repeated divisor row must be kept distinct. The cube assertion is conditional on an actual chain, as the public statement shows.

### How much of that observation can one direction supply?

Compare [bpt_cube](BPtCube.lean#L23) with [bpt_single](BPtSingle.lean#L24). The latter keeps the following requirements jointly for any given $l=i+1$ and the same layer $H$.

* A list of $l$ distinct abscissae sits inside a signed list of $2^l-1$ affine points.
* Every signed point passes the original position test. It passes the test against the earlier list precisely when its abscissa is fresh there.
* The two readings at $2^i$ and $2^l$ and all corner comparisons hold simultaneously on each grid outside a finite prime exception, after fixing the lists and the row.

There is no requirement on how the lists were generated by spans. Lean proves this entire conjunction equivalent to **independence at depth one**, for each positive $l$. The forward proof obtains the lists from [bex_checks](../bsd-excursion/BExChecks.lean#L40), then applies [bin_comparison](../bsd-intersections/BInComparison.lean#L31) and joins the prime exceptions. For the reverse, a positive length gives an actual marked pair. That pair passes the first test, so [bpt_first](BPtStep.lean#L47) applies.

Thus an argument that extracts $l$ independent directions from just these observations would also have to prove that one direction always supplies $l$ independent directions. The statement leaves the original span history intact in bpt_cube. It neither turns a sampled list into a genuine cube of independent generators nor proves a counterexample to BSD.

## Growth of the original totals

For a repeated divisor row $H$ of this same coefficient, write $T_H$ for its double running sum and $A_p$ for its [stride reading](../bsd-growth/BKBase.lean#L24). In ordinary count notation, at $n=pc+a$ they give

$$
T_H(c)=\sum_{m=1}^c(c+1-m)H(m),\qquad A_p(n)=\sum_{m=1}^c(n+1-pm)H(m).
$$

The discrepancy $pT_H(c)-A_p(n)$ is $(p-1-a)\sum_{m=1}^cH(m)$. [bpt_error](BPtError.lean#L22) bounds $dpT_H(c)-dA_p(n)$ by $o(n^2)$ uniformly in all the marks as $c$ grows. [bpt_remainder](BPtError.lean#L56) also bounds $(p-d)A_p(n)$ by $o(n^2)$ when $2c^2\le p$. The notation means that for each positive count $k$ there is a threshold beyond which the absolute value times $k$ is at most $n^2$. [The public proof](BPtReturn.lean#L119) obtains the first-sum estimate from bcv_first for every repeated row. Neither error bound assumes fading.

[bpt_test](BPtTest.lean#L30) proves that fading of $H$ is equivalent to $k|dA_p(n)|\le n^2$ on all sufficiently late pairs, for every positive $k$. The reverse direction uses [access](BPtAccess.lean#L22) with $p>4c$, which guarantees $p\le 2d$. [bpt_joint](BPtJoint.lean#L34) restricts this test to marked descents when [BPtRoom](BPtRoom.lean#L24) holds. The forward implication uses fading. The reverse implication uses the room hypothesis to get a wide pair at each late ordinate. The descent supplies the observations, while the bound on their size is still required.

## Checking the restrictive conjunctions

The [kernel review](../verification/bsd-positions/review.txt#L20) finds 159 types or definition bodies whose dependencies include both BUIndependent and BOThin. There are 17 places where their paths first meet. All [ten theorem types naming BUBSD directly](../verification/bsd-positions/review.txt#L214) put it on one side of an equivalence. This is a review of the verified closure. It cannot rule out a new proof from these facts.

Three cases matter for the proposed identification.

* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) identifies a simultaneous test with **the conjunction** of independence and fading at the same depth. Its [left side](../bsd-moving-prime/BMvMeet.lean#L23) already requires a small reading on the selected grid for every sufficiently late cutoff. Producing the grid does not prove that inequality.
* [bam_joint](../bsd-amplification/BAmJoint.lean#L25) supplies a point and opposite observations from independence. The inner clause beginning at [the growth comparison](../bsd-amplification/BAmJoint.lean#L57) is an equivalence. Extracting it supplies a way to test fading and still requires a proof of one side.
* [bex_checks](../bsd-excursion/BExChecks.lean#L40) shows how much one direction already supplies. Its own marked tests across **all** positive depths are equivalent to the first independent step. A list of length $i$, or its many observed cells, needs a separate argument for strict descent relative to each earlier span.

The [new dependency paths](../verification/bsd-positions/review.txt#L319) show that bpt_same uses neither BUFree nor BOThin. The proof of bpt_rank uses no BOThin or BOFades. The proof of bpt_joint uses no BUFree or BUIndependent. The proof of bpt_cube goes through [bin_joint](../bsd-intersections/BInJoint.lean#L28), whose larger conclusion includes a [conditional consequence of fading](../bsd-cube/BCuOutput.lean#L26). The cube proof uses its grid component. The [proof of bpt_single](../verification/bsd-positions/review.txt#L359) also invokes a theorem that contains growth comparisons, bex_checks. It uses the existence of the lists and their pole conditions. Neither proof takes fading as a premise.

## First outstanding implications

[bu_step](../bsd-general/BUClaim.lean#L37) separates the goal into the depth-zero estimate and a successor equivalence. The former needs the bound on $dA_p$ at the original coefficient, even with the earlier list empty. For the latter a strict enlargement must force this bound on the next row, and fading on the next row must supply an enlargement satisfying every strict descent. A fixed finite grid, positive multiplicity on it, and the two small discrepancies leave $dA_p$ itself uncontrolled. A counterexample would require a nonsingular equation and depth with one side proved and the other refuted. For failure of fading one fixed positive $k$ needs violations beyond every cutoff.

## Verification

Run from the parent directory with the shared guard. The replay script checks the prepared compiler, flags, [staging patch](../audit/direct-cycle.patch), source, imports and object hashes before running a new kernel driver. Only the preceding local result and sibling modules are imported. The [audit](check_positions.py) compares inherited declarations and proofs with the pinned negative package. The [dependency review](review_positions.py) examines theorem statements separately from proof dependencies. The [finite examples](readings.py) supply no proof data.

~~~sh
python3 -B bsd-positions/check_positions.py --build
python3 -B bsd-positions/replay_checked.py
python3 -B bsd-positions/check_positions.py --inventory
python3 -B bsd-positions/test_positions.py -v
python3 -B bsd-positions/review_positions.py
python3 -B bsd-positions/readings.py
~~~

The [guarded build excerpts](../verification/bsd-positions/build.txt) cover 23 new modules and 42 declarations. Every final axiom report is empty. Earlier attempts exposed three proof errors and a guard interruption. The first kernel check also rejected a new use of And.symm. The revised proof uses the two projections directly. No exception was added to the audit.

The [final replay](../verification/bsd-positions/replay.txt) validated 1,966 compiled modules, compared all three binder domains with polar_select, replayed 11,103 declarations in an empty kernel and rejected a corrupted bpt_return proof. Of the 8,791 recorded theorems, 6,350 occur in the general proof without Nat or the field model. The [inventory](../verification/bsd-positions/summary.json) tracks 2,012 input hashes, 82 host declarations and 14 project primitives. The directions, views and selection files matched commit `4fe8bb34e` byte for byte. Lean still supplies logical elimination, binding, reduction and kernel checking.

The [common audits](../verification/bsd-positions/audit.txt) cover seven lock tests and 134 thermal tests. After an interruption during the standalone thermal rebuild, the same 682 sources and thermal driver were checked with the project's guarded compilation helper. The fresh thermal output matched its saved inventory byte for byte. The [finite checks](../verification/bsd-positions/readings.txt) cover 136 marked grids, 3,014 pairs of deletions, 12,056 signed stride comparisons and 22 distinct fixed-point pairs of cells.

All [17 branch tests](../verification/bsd-positions/tests.txt) passed, including the inventory comparison, deliberate changes to premises and dependencies, the common-grid comparison across the two theorems, and the finite readings.
