# What one negative entry forces

**[The internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.** This proof identifies exactly how much of the cancellation test follows from a single finite observation. It works with the original coefficient, the two signs of its entries and the two existing scans.

[BNgResult](BNgReturn.lean#L21) states the result and retains [BMvResult](../bsd-moving-prime/BMvReturn.lean#L22) on the same solution. [bng_return](BNgReturn.lean#L96) takes the unchanged input of [polar_select](../polarization/RHPolarSelection.lean#L46). The proof constructs the result before recording membership. The [closed model](BNgModel.lean#L21) supplies a nonvacuous instance.

## How much cancellation is forced?

Fix a nonsingular equation, its mask and any depth $i$. Write $G=D^iF$ for the existing divisor passes on its coefficient. The two scans give

$$
T_G(n)=\sum_{j=1}^{n}(n+1-j)G(j),\qquad
A_G(n)=T_{|G|}(n),\qquad C_G(n)=A_G(n)-|T_G(n)|.
$$

[C_G is the existing loss](../bsd-cancellation/BClLate.lean#L21). It equals twice the smaller of the positive and negative totals. All three readings are fixed up to the original row equality. The proof uses integer comparisons on those rows.

[bng_cut](BNgCut.lean#L21) proves that $C_G(m)>0$ exactly when there is a negative entry in the prefix through $m$. The unit contributes positively. [bng_growth](BNgGrowth.lean#L24) proves the following statements equivalent **at every depth**.

1. Some $G(d)$ is negative.
2. A fixed $K>0$ satisfies $m^2\le K C_G(m)$ at arbitrarily late $m$.
3. For every count $L$, eventually $Lm\le C_G(m)$ at **all** positive endpoints.

Here is why one finite observation suffices.

* If $G(d)<0$ and $j$ is coprime to $d$, the existing factor rule gives $G(dj)=G(d)G(j)$. The sign reverses whenever $G(j)$ is nonzero and the magnitude cannot decrease. Let $R$ be $G$ restricted to indices coprime to $d$. [bng_rough](BNgRough.lean#L97) proves $A_R(n)\le C_G(dn)$ for every positive $n$. Both signs of $G$ at $dn$ receive at least the larger of the two sign totals of $R$ at $n$.
* [bng_peak](BNgPeak.lean#L22) combines this with [the existing lower bound on the restricted absolute total](../bsd-depth-mass/BMdUniform.lean#L26). It needs neither a free point nor a bound on the signed total.
* [bng_rate](BNgLinear.lean#L82) proves that if $Ln\le C_G(n)$, then $Lm\le C_G(m)$ for every $m\ge n$. Both sign totals are sums of nondecreasing prefixes. The proof controls both before taking the lesser, so a change in the dominant sign is allowed. Choose a quadratic peak with $n\ge KL$. This supplies the whole tail at rate $L$.
* Conversely the rate $L=1$ gives a positive loss and hence a negative entry.

## The original coefficient also controls every multiple

At depth zero [bng_zero](BNgGrowth.lean#L70) proves a stronger equivalence. A single negative $F(n)$ is equivalent to the existence of positive constants $K,L$ such that at arbitrarily late **common** endpoints

$$
m^2\le K C_F(m),\qquad A_F(m)\le L C_F(m).
$$

The [previous proof for a reversing square](../bsd-depth-mass/BMdBand.lean) used a special prime column. Here the negative entry itself supplies a prime. [bng_first](BNgFirst.lean#L22) extracts a negative prime power and descends that same column until $d=p^j$ satisfies $u=F(d)>0$ and $F(pd)=-b\le0$. A zero in the column is allowed.

[bng_ladder](BNgLadder.lean#L41) applies the original two-step recurrence on both the bare column and the column through $n$. It proves

$$
F(p^2dn)+p F(d)F(n)=F(pd)F(pn)
$$

for **every positive $n$**, including multiples of $p$. Consequently the weights $pu,b,1$ balance the three signed entries exactly. [bng_signed](BNgSigned.lean#L21) proves that each of the two weighted sign sums covers $|F(n)|$. [bng_pack](BNgPack.lean#L73) transports the comparisons through both scans. The fixed multipliers account for possible overlaps between the three sets of indices. [bng_base](BNgBase.lean#L24) gives the full bound

$$
A_F(n)\le (pu+b+1)\, C_F(p^2dn).
$$

[bng_often](BNgLate.lean#L22) uses [the existing stopping argument](../bsd-cancellation/BClStop.lean) to find arbitrarily late endpoints where this also controls a fixed fraction of the absolute total at that same endpoint.

## Where the marks enter

The earlier [two markings](../bsd-moving-prime/BMvPair.lean#L23) show why it matters which part of a paired reading we use. In [bng_joint](BNgJoint.lean#L21) the same prime $p$ carries a [run of length $i$](../bsd-paired-powers/BPySteps.lean#L43) and its remaining count $c$ and position sum. Suppose a count $b$ satisfies

$$
c+b\ge p,\qquad i^2+b^2<p.
$$

Then each layer $G_j$ through $i$ has a negative entry at $p$ or $p^2$. Every one of those layers has strictly positive loss at $p^2$ and satisfies both growth bounds above. The constants for later cuts can depend on the layer.

Here is the restriction that does the work. [bng_cell](BNgCell.lean#L22) uses the actual marked count to obtain $G_i(p)=p-c$. Thus $G_j(p)\le b$ on every earlier layer. If that entry is nonnegative, [bng_square](BNgSquare.lean#L22) uses the two existing prime columns, one retained and one omitted, to bound

$$
G_j(p^2)+p=F(p)G_j(p)+G_j(2^2)\le b^2+i^2<p.
$$

The source uses the omitted prime supplied by the mask. The marks and the sign calculation use the same equation. The count determines this estimate. The position sum stays tied to the same run but the inequality discards it. The recovery of independence uses the separate span condition in [bpy_chain](../bsd-paired-powers/BPySteps.lean#L79). A local count comparison alone does not recover a free point.

For example, $y^2=x^3-7x+10$ at $p=11$ has fourteen affine hits. Three distinct local removals leave $c=11$. Choose $b=0$. The following values are from the [finite calculation](../verification/bsd-negative/readings.txt).

| Depth | Entry at 11 | Entry at 121 |
|---:|---:|---:|
| 0 | −3 | −2 |
| 1 | −2 | −4 |
| 2 | −1 | −5 |
| 3 | 0 | −5 |

This example checks the arithmetic for three removals. It makes no assertion about three independent points.

## Which conjunction constrains the point?

[The original comparison](../bsd-cancellation/BClForced.lean#L60) already fixes the three totals across allowed representatives of the mask, layer and endpoint. The question is how much of the point information reaches those totals.

* [A single insertion](../bsd-paired-powers/BPyStep.lean#L22) decreases the surviving count by one, decreases the position sum by the removed cell's index, and raises the prime entry by one. Thus the bound $c+b\ge p$ on a run is exactly $F(p)+i\le b$ by [bmv_trace](../bsd-moving-prime/BMvCells.lean#L39). It no longer mentions the individual cells.
* [The full run](../bsd-paired-powers/BPySteps.lean#L43) also tests **every challenger** in the enlarged span. [bpy_chain](../bsd-paired-powers/BPySteps.lean#L79) applies [bsg_meet](../bsd-signal/BSgMeet.lean#L33) to precisely that clause to recover freedom. The numerical condition in bng_joint is used for the signed estimates. The proof extracts independence before applying it.
* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) requires both a run and a small corrected total at the same prime at every sufficiently late endpoint. Its conclusion is $\mathrm{BMvMeet}\leftrightarrow(\mathrm{BUIndependent}\land\mathrm{BOFades})$. The construction of that joint witness takes **both** inputs.

The distinction can be tested on the existing $y^2=x^3+8$ example. [bcl_both](../bsd-cancellation/BClPair.lean#L54) gives a free point and a dependent point. After any finite prime exclusion one can find a common retained $p$ with $F(p)=0$ where both pass [the mark test](../bsd-center/BCnMark.lean#L21). Consequently $G_1(p)=1$ and each count is $p-1$. Taking $i=b=1$ meets both numerical inequalities since the original mask omits 2. [bmv_pair_read](../bsd-moving-prime/BMvPair.lean#L39) also gives identical corrected readings at every positive endpoint at the chosen prime.

At $p=11$, [the arithmetic check](../verification/bsd-negative/readings.txt#L1) gives counts $10,10$ and position sums $634,659$. Both have $G_1(121)=-10$ and loss $17176$ at 121. The two marks illustrate why this count and cancellation test cannot certify a **proposed** point as free. The existence question for the whole curve remains separate.

## What is still needed for BSD?

The test [BOFades](../bsd-order/BOThin.lean) asks, for every $k>0$, for one threshold after which

$$
k(A_G(m)-C_G(m))\le m^2
$$

at every endpoint. A lower bound on $C_G$ can leave a large difference. Even the simultaneous bounds proved here at depth zero only require one negative coefficient. The proof does not show that every curve satisfies the grid inequality, that an independent chain gives the required estimate on the difference, or that fading supplies such a chain. At depth zero the empty chain exists, leaving the unconditional bound on the difference as a necessary first case.

At the example cut, $A_G(121)=17709$ and $C_G(121)=17176$. The remaining $533$ passes the comparison for $k=27$ and fails it for $k=28$ since $14391\le14641<14924$. One such cut does not decide an eventual bound.

The [dependency review](../verification/bsd-negative/review.txt#L214) found ten theorem types mentioning BUBSD directly in this replay. Each puts it on one side of an equivalence. The [dependencies of bng_growth](../verification/bsd-negative/review.txt#L493) contain neither BUFree, BUIndependent nor BOFades. BOThin occurs because [bmd_uniform](../bsd-depth-mass/BMdUniform.lean#L26) proves a conjunction about the **absolute** row including its failure to be thin. The proof uses the peak component. The [joint result](../verification/bsd-negative/review.txt#L504) additionally depends on the span tests through bpy_chain. This review describes the existing proofs and leaves other derivations open.

## Reproduction

Run from the parent directory with the shared single-process guard.

~~~sh
python3 -B bsd-negative/check_negative.py --build
python3 -B bsd-negative/replay_checked.py
python3 -B bsd-negative/check_negative.py --inventory
python3 -B bsd-negative/test_negative.py -v
python3 -B bsd-negative/review_negative.py
python3 -B bsd-negative/readings.py
~~~

The new modules import only the preceding local result and one another. Replay requires the pinned local sources, preparation patch, compiler, flags and checked build cache. The general proof uses the inherited host rules recorded in the inventory. Only the separate model uses the concrete tower. The finite examples contribute no proof data.

The [guarded build](../verification/bsd-negative/build.txt) checked 17 new modules in three increments. Lean reported no axiom dependencies for all 29 local declarations. The guard stopped one attempt when a different Lean job was active. The last increment succeeded on retry. The [fresh replay](../verification/bsd-negative/replay.txt) verified 1,943 compiled modules, matched the three input domains to polar_select, replayed 11,062 declarations in an empty kernel and rejected a corrupted bng_return proof. The [inventory](../verification/bsd-negative/summary.json) records 8,760 theorems including the closed model, of which 6,319 occur in the general proof. The local files Directions.lean, profiles/RHViews.lean and polarization/RHPolarSelection.lean match commit `4fe8bb34e` byte for byte.

All [13 package tests](../verification/bsd-negative/tests.txt) and [141 datum and thermal tests](../verification/bsd-negative/audit.txt) passed. The [finite checks](../verification/bsd-negative/readings.txt) cover 36,000 cuts, 32,558 coprime comparisons and 367 recurrence checks including 44 multiples of the prime. They also check 304 full loss bounds and 323 comparisons across layers. The script skips the primes dividing the mask.
