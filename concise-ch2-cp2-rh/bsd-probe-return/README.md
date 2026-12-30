# What the signed readings determine about a marked chain

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** [byd_direct](BYdDirect.lean#L44) starts with the exact input of [polar_select](../polarization/RHPolarSelection.lean#L46). The [joint result](BYdJoint.lean#L25) checks the original chain against the signed readings. [byd_return](BYdReturn.lean#L26) records both results and their predecessors on the same tables.

## Where the information lives

The [original problem](../bsd-general/BUClaim.lean#L20) fixes a nonsingular short equation, its [mask](../bsd-general/BUMask.lean#L18), and its coefficient $F$. Write $G$ for an actual depth-$i$ divisor row of $F$. Keep these inputs fixed. The [grid scan](../bsd-tail/BARead.lean#L20) with marked pairs $I$ returns a surviving affine count $c_I$ and a sum of positions. The existing [signed reading](../bsd-moving-prime/BMvCells.lean#L22) uses the count. In ordinary notation its value is

$$
U_I(n)=T_G(n)+pY_{p^2}(n)-(p-c_I-i)Y_p(n),\qquad
Y_d(n)=\sum_{1\le j,\,dj\le n}(n+1-dj)G(j),\quad T_G=Y_1.
$$

The mark argument already occurs in the reading. It does not change the equation, the coefficient, the divisor depth, or either stride. [byd_supply](BYdRead.lean#L49) proves existence and uniqueness up to row agreement at every positive endpoint for each completed scan. An arbitrary predicate is only used through a completed scan. No decidability of arbitrary predicates is assumed.

If $c_J+q=c_I$, [byd_multiple](BYdLoss.lean#L22) gives the exact equation

$$
U_J(n)+qY_p(n)=U_I(n).
$$

In particular, inserting a pair whose cell survives subtracts $Y_p(n)$. Inserting an absent cell leaves the reading unchanged. Both statements hold at the **same** endpoint. The [count theorem](BYdCount.lean#L23) recovers the multiplicity at any nonzero stride. For a chain of length $i$ at a prime where all the original step constraints hold, a trial value $j$ satisfies $U_{\mathrm{marks}}+jY_p=U_{\varnothing}$ exactly when $j=i$ up to row agreement. This uses [bmv_cells](../bsd-moving-prime/BMvCells.lean#L29). The numerical identity by itself only counts removals. The independence test still uses the line and recovery conditions.

### A concrete loss of information

On $y^2=x^3-7x+10$ take $I=\{(1,2),(-1,4)\}$ and $J=\{(2,2),(-2,4)\}$. At every prime $p>3$, both remove two distinct cells whose indices sum to $2+7p$ under the [existing numbering](../bsd-local/BQCell.lean#L28). Both scan outputs therefore agree. At $p=5$, $i=2$, $n=1000$ the [finite calculation](../verification/bsd-probe-return/readings.txt) gives

| Marks | Affine count left | Index sum left | Signed output | After inserting $(1,2)$ |
|---|---:|---:|---:|---:|
| $I$ | 7 | 92 | 14652 | 14652 |
| $J$ | 7 | 92 | 14652 | 26850 |

Here $Y_5=-12198$. The increase in the second row is the subtraction of this negative value. This example illustrates the query. It makes no assertion about independence of these lists. Lean uses none of these numerical samples.

## Why the query works arbitrarily late

The existing [prime recurrence](../bsd-paired-powers/BPyBalance.lean#L98) and omitted column give
$G(p)=F(p)+i$, $G(p^2)+p=F(p)G(p)+G(4)$ and $0\le G(4)\le i^2$ at every retained prime. [byd_base](BYdBase.lean#L22) bounds $p$ by $i^2+(k+i)k+k$ if both entries have magnitude at most $k$. Thus [one entry exceeds any fixed bound](BYdPair.lean#L21) at every sufficiently large prime.

[byd_peak](BYdPeak.lean#L22) takes the second difference of the double total. If three consecutive values are bounded in magnitude by $k$, the entry at the last index is bounded by $4k$. Apply this to the very same coefficient at the corresponding multiple of any positive spacing. [byd_stride](BYdStride.lean#L23) proves that $|Y_d|$ exceeds any prescribed magnitude arbitrarily late at **every depth**, without a chain or a square bound.

For a fixed prime and prescribed lower endpoint and magnitude, [byd_late](BYdSpan.lean#L50) supplies an endpoint $n$, unmarked output $u$ and stride value $z$ with $|z|>k$. These are chosen before any query. At any such endpoint and for all boxes meeting [BCeWide](../bsd-cell-return/BCeWide.lean#L22), the following statements hold together.

* [byd_hit](BYdHit.lean#L27) identifies every rational pair in the box. The change from $u$ has magnitude greater than $k$ exactly for points of the short equation.
* [byd_window](BYdSpan.lean#L23) carries that answer through every line calculation and seed set in the box. [BYdSpan](BYdSpan.lean#L39) asks for agreement at all qualifying endpoints and all sufficiently wide primes outside the specified support. The witness argument [byd_span](BYdRank.lean#L21) rules out vacuous truth.
* [byd_rank](BYdRank.lean#L40) proves the original independent-chain test for any requested length using these observations. The [existing rule](../bsd-finite-span/BZkStep.lean#L23) includes the old family, every new challenger, a further new position and failure of the reverse recovery.
* [byd_seeds](BYdSeeds.lean#L23) starts from any actual choice of the marked pairs along a chain. One seed family $T$ consists exactly of their abscissae. Before any row or finite prime support is specified, that family works at all depths and for all presentations of those rows. Every query recovers the original closed family $C$. For every proposed next $x$, the observed step holds exactly when $x$ is live and free over **that** $C$.

## A test for excess freedom in the count

There is a way to check whether the numerical multiplicity alone detects the next independent direction. [byd_inside](BYdInside.lean#L23) uses [bsr_single](../bsd-span-growth/BSrSingle.lean#L23) on a single free enlargement. For any prescribed count $i$ it obtains a list of exactly that length, entirely inside that one enlarged family. Every marked position is free over the earlier family and fails the freedom test over the enlarged family.

[byd_flat](BYdFlat.lean#L34) instantiates this on $y^2=x^3+8$ with the [existing point witness](../bsd-cancellation/BClPair.lean#L54), starting from the empty family. The marks are fixed **before** the observation depth $j$. [byd_recover](BYdRecover.lean#L35) proves that for each actual row, outside a finite support, the two outputs recover $i$ at arbitrarily late endpoints with arbitrarily large stride. Their square comparison for the marked output is still the original fading question at $j$. Even the numerical choice $i=j$ can therefore occur entirely inside one enlarged family.

This proves a precise limitation. The numerical multiplicity cannot certify that a marked position is a further free extension over the enlarged family. It says nothing against the existence of an independent chain elsewhere on the curve. No value for the rank of this example is asserted.

## What changes under square normalization

[BOThin](../bsd-order/BOThin.lean#L20) asks whether for every positive $k$, eventually at **all** positive endpoints, $k|T_G(n)|\le n^2$. Three comparisons locate the remaining question.

1. **The same difference.** [byd_change](BYdChange.lean#L32) proves that the difference made by removing a surviving cell passes the square test exactly when $G$ does. It uses both directions of the stride comparison. A missed cell gives zero change. Therefore [byd_test](BYdTest.lean#L24) gives the exact implication inside the equivalence, for a pair in a qualifying box
   $$
   \text{difference passes}\quad\Longleftrightarrow\quad
   (\text{pair lies on the curve}\ \Longrightarrow\ \text{depth }i\text{ fades}).
   $$
   [byd_at](BYdAt.lean#L36) substitutes the simultaneous signed query for point membership. When the pair is on the curve, applying this equivalence requires the full tail estimate.
2. **A fixed marked reading.** The [actual surviving count](BYdBoundScan.lean#L22) lies between zero and the original affine count. [byd_bound](BYdBound.lean#L22) uses the existing trace saving to bound $|p-c_I-i|\le p$ outside a finite support determined before $I$. The [old correction identity](BYdRead.lean#L22) and its [inversion](BYdFixed.lean#L28) then show that each completed marked reading passes the square test exactly when $G$ does.
3. **All marked readings.** [byd_both](BYdBoth.lean#L22) chooses one finite exclusion, extending any prescribed one. Fading at $i$ is equivalent to a single test with the following order. For each positive $k$, one cutoff $b$ works simultaneously for every prime outside the exclusion, every choice of marks and every positive $n\ge pb$. Conversely this uniform assertion includes the unmarked scan at a single allowable prime, which suffices for inversion. This does not say that success at just one endpoint for some specially chosen marks suffices.

### Which conjunction is still missing?

[byd_rank](BYdRank.lean#L40) recovers independence of length $j$ from the signed queries on depth $i$ for **all** $i,j$. Taking $j=i$ is permitted. The square test on a surviving cell still asks precisely for fading of that depth. [bzk_rank](../bsd-finite-span/BZkRank.lean#L57) and [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) retain a conjunction of independence and fading. Substituting equal indices or recording the conjunction with the membership rule supplies neither implication between the two terms.

By [bu_step](../bsd-general/BUClaim.lean#L37), the remaining requirements are fading of the original row at zero, and at each depth the equivalence of next-row fading with the existence of the original [admissible enlargement](../bsd-general/BUChain.lean#L30). Recovery from large **absolute** differences arbitrarily late does not imply any particular **square-normalized** tail. No failure of the original equality follows either.

The point example [BClPair](../bsd-cancellation/BClPair.lean#L38) also mentions both tests. Its [BCnSample](../bsd-center/BCnSample.lean#L37) equates fading to a family of [mesh estimates](../bsd-bounds/BGrMesh.lean#L24). The available [linear bound](../bsd-bounds/BGrLinear.lean#L45) is on each entry of $G$. The mesh estimates concern the double totals and still require proof.

A separate search outside the compiled closure found [BMkResult](../bsd-remainders/marks/BMkReturn.lean#L21). It supplies a free and a dependent mark fitting the same first pass. Its independence conclusion concerns length one, with no fading conclusion.

The [review](../verification/bsd-probe-return/review.txt#L12) found 42 declarations with matching depth names on the two tests. Only the definition of `BUClaim` contains their literal direct equivalence. The review indexes the matching statements and their actual proof dependencies. Literal matches can miss aliases and compositions. No non-derivability claim is made. The choice to test an insertion at fixed depth is exploratory. All rows, cells, totals and line tests in that experiment are the original ones. No extra span, rank, growth bound or outside identification is assumed.

## Verification

[Clean guarded build](../verification/bsd-probe-return/build.txt) · [Empty-kernel replay](../verification/bsd-probe-return/replay.txt) · [Source and theorem inventory](../verification/bsd-probe-return/summary.json) · [Datum and predecessor audit](../verification/bsd-probe-return/audit.txt) · [Tests](../verification/bsd-probe-return/tests.txt)

The clean build checked 35 theorems and 11 definitions across 27 modules with empty axiom reports. All 18 package tests passed. One module was automatically rebuilt after the guard stopped its first process. The empty-kernel replay verified 2,722 compiled modules and 12,602 declarations, checked 10,004 complete theorem statements and rejected a corrupted return proof. The general proof contains 7,563 theorems without Nat or the concrete field model.

The direct theorem and aggregate are checked against the binder domains of the locked datum. Only the [closed witness](BYdModel.lean#L21) uses the concrete model. The [checker](check_probe_return.py) pins the predecessor sources and kernel, records the proof suppliers, and checks that the rank calculation is independent of the square test and the square comparison is independent of the chain. The [statement and dependency index](../verification/bsd-probe-return/review.txt) lists each declaration beyond the datum for the direct theorem. Host logic remains inherited from the original selection. Independence from Lean has not been established.

To repeat the checks from the project directory under the existing single-process guard, run

```sh
python3 -B bsd-probe-return/check_probe_return.py --build
python3 -B bsd-probe-return/replay_checked.py
python3 -B bsd-probe-return/review_probe_return.py
python3 -B bsd-probe-return/test_probe_return.py -v
python3 -B bsd-probe-return/readings.py
```
