# What survives a count, and what must cancel?

[The general internal rank equality](../bsd-general/BUClaim.lean) remains open. This package uses two scans already in the proof. The first scans cells on the cubic. The second adds the coefficients at the divisors of each index and takes two running sums.

* **A fresh mark.** After any fixed list, the sum of the remaining cell indices identifies the next rational point, including its sign, when compared outside finite exceptions. The count alone can agree for a free point and a point already in the old span.
* **A small positive depth.** If any positive number of divisor passes satisfies the size test, the original negative coefficients, weighted by the reciprocal of their indices, must have unbounded sum. This holds after any fixed finite omissions, including those needed to compare the two marks.

The [joint result](BAJoint.lean) uses the same equation, the same unit and the original growth predicate throughout. A distinguishing observation need not occur in that predicate. Neither statement assumes that a free point implies smallness or that smallness supplies one.

## What the two outputs say about a point

[CountRead](../number-theory/CountDivisorRead.lean) advances through the positive indices. A hit at index $t$ increments its first output by one and its second by $t$. For a fixed list $F$ of rational points at distinct abscissas, use this scan on the remaining affine cells of the original [prime grid](../bsd-local/BQCell.lean). Call its outputs $c$ and $s$. The existing [projective tally](../bsd-removal/BVTally.lean) retains $c+1$.

Take a further fixed point at a fresh abscissa. Exclude the primes needed for its reduction and for avoiding previous marks. If it occupies cell $t$, [ba_remove](BARead.lean) gives the two outputs $c',s'$ after its removal,

$$
c'+1=c,\qquad s'+t=s.
$$

[ba_take](BATake.lean) proves both equations together by following the original scan up to the removed position, at it, and past it. Thus two candidate removals have identical counts. Their second outputs agree exactly when their cells coincide. Two different rational pairs occupy different cells outside one finite exception by [bv_pair](../bsd-removal/BVSight.lean). [ba_identify](BAIdentify.lean) therefore recovers equality of **both coordinates** from agreement of the second outputs outside a finite exception. The earlier list is fixed and common to the two scans.

This distinction can occur over any nonempty independent selection admitting a free extension. Write the old span as $C=D[x]$ with $x$ its last generator. Apply the [strict decrease](../bsd-general/BUSpan.lean) at $x$ itself. It gives $z$ in $D[x]$ outside $D$ with $x$ outside $D[z]$. This $z$ misses all earlier marks and also misses $x$. [ba_inside](BAAlternative.lean) uses it as a fresh mark in $C$. It cannot be free over $C$.

[ba_comparison](BAJoint.lean) compares that choice with the given free extension. A single positive multiplier excludes the exceptions for both. At every retained prime the counts match and the second outputs differ. The **same** divisor reading fits the counts of both lists. Its size test agrees with that of the original curve, and if it passes then the cancellation below holds on that very input.

For a [finite check](readings.py) take the earlier [example at 19](../bsd-removal/README.md#a-test-at-19) on $y^2=x^3+217^3$. The full grid has 27 hits with index sum 4,606. Keep the first mark $P$ at index 244.

| Second mark | Removed index | Remaining affine count | Remaining index sum |
| --- | ---: | ---: | ---: |
| $Q$ | 144 | 25 | 4,218 |
| Tangent output from $P$ | 127 | 25 | 4,235 |
| $-Q$ | 239 | 25 | 4,123 |

The first two rows illustrate the free and dependent alternatives. The third tests the sign. At 131 the tangent output coincides with $P$ on the grid, so the fresh removal comparison needs its exception condition. These calculations check the observations. The general argument does not rely on this example.

## Why negative weight must grow

Write $F$ for the original [BUCoeff](../bsd-general/BULocal.lean), optionally with any fixed finite set of additional prime omissions. In ordinary coordinates write

$$
DF(i)=\sum_{d\mid i} F(d),\qquad
M_G(N)=\sum_{i=1}^N (N+1-i)G(i),\qquad F^-(d)=\max(0,-F(d)).
$$

Suppose the original [BOFades](../bsd-order/BOThin.lean) holds at some positive depth. Fix any cutoff $b\ge1$. Take a positive multiple of all indices through $b$ and omit its prime divisors as well. Call this last reading $G$. Then $G(1)=1$, the next entries through $b$ vanish, and [every entry](BAFilter.lean) is either zero or the same as in $F$. The [finite omission theorem](../bsd-omission/BEFinite.lean) preserves the growth decision. The extra multiplier is fixed before choosing $N$.

[ba_small](BASmall.lean) supplies a positive endpoint with

$$
4M_{DG}(N)\le N^2.
$$

At depth one use magnification four directly. At a higher depth the [earlier sign result](../bsd-growth/BKCancel.lean) gives a negative double total one pass earlier. [bk_earlier](../bsd-growth/BKSign.lean) then gives one for $DG$. This uses a one-sided inequality at one endpoint. It does not require an assumption that fading descends through the passes.

A coefficient at $d$ enters the first divisor pass precisely at multiples of $d$. [ba_fold](BAFold.lean) interchanges the two running sums with that scan. [The spacing estimates](BATriangle.lean) give

$$
M_{DG}(N)=\sum_{d=1}^N G(d)T_d(N),\qquad
T_d(N)=\sum_{1\le i\le N/d}(N+1-id),\qquad
0\le dT_d(N)\le N^2,\quad 2T_1(N)=N^2+N.
$$

Until the cutoff only the unit contributes, so $N>b$. The unit already contributes more than half the square. Every negative term beyond the cutoff costs at most $N^2 F^-(d)/d$. Thus

$$
\frac{N^2}{2}\le T_1(N)\le M_{DG}(N)+N^2\sum_{b<d\le N}\frac{F^-(d)}d,
\qquad
\boxed{\sum_{b<d\le N}\frac{F^-(d)}d\ge\frac14}.
$$

The reciprocal comes from the spacing bound. [BACharge](BACharge.lean) clears the divisions at any positive common multiple $l$ through $N$. A nonnegative coefficient contributes zero. Otherwise the charge $v_d$ is a count satisfying $lF(d)+dv_d=0$. [ba_supply](BACharge.lean) constructs a scan for every such $l$. [ba_column](BAColumn.lean) shows $lG(d)T_d(N)+N^2v_d$ is a count. [ba_compare](BACompare.lean) adds these inequalities starting strictly after $b$, and [ba_interval](BAInterval.lean) obtains the bound for every clearing of that same interval.

[ba_stack](BAStack.lean) takes the endpoint just found as the next cutoff. For a prescribed count $k$, use $4k$ disjoint intervals. Every sufficiently long prefix has at least $k$ units of negative weight, by [ba_unbounded](BAStack.lean). This is a statement about all sufficiently large endpoints of **one fixed** $F$. Only the auxiliary $G$ varies with the cutoff.

For example on the same curve, omitting the extra primes 13, 37 and 61 in $F$ gives these first qualifying endpoints after omitting in $G$ the primes through each cutoff.

| Cutoff | Endpoint | $M_{DG}(N)$ | Negative weight on the interval, rounded |
| ---: | ---: | ---: | ---: |
| 1 | 60 | 899 | 0.80710 |
| 60 | 207 | 10,660 | 1.30767 |
| 207 | 961 | 230,689 | 2.21454 |

The finite checks use exact integers. On $y^2=x^3+1$, $F(7)=-4$ already gives more than a quarter of negative weight, yet no endpoint through 1,000 passes the displayed upper test for $G=F$. Neither calculation decides eventual growth.

## What remains open

The sum of indices locates a candidate when the previous list is fixed. The divisor readings use the counts. Equal counts do not certify freedom of a named candidate, even if the same growth observations accompany them. This does not rule out a growth criterion for the **existence** of some independent list.

The missing work is to show the depth-zero size bound and to prove that the full eventual cancellation at each successive depth is equivalent to the availability of another free choice. The interval bound is necessary. No converse is used. The internal question and its [ordinary identification](../bsd-general/IDENTIFICATION.md) remain unchanged.

## Verification

Run from the project root.

~~~sh
python3 -B bsd-tail/check_tail.py --build
python3 -B bsd-tail/check_tail.py --replay
python3 -B bsd-tail/check_tail.py --inventory
python3 -B bsd-tail/test_tail.py -v
~~~

[ba_return](BAReturn.lean) derives the result from the input of [polar_select](../polarization/RHPolarSelection.lean#L46) before recording it. [ba_model](BAModel.lean) uses the existing closed model. The [fresh replay](../verification/bsd-tail/replay.txt#L3874) compiled 891 source modules, including 21 here, and checked the three binder domains. All 41 new theorems and 13 definitions reported no axioms. The guard discarded and retried three inherited object files. The replay finished and rejected a corrupted proof.

The general proof used 5,642 declarations including 4,510 theorems without Lean natural numbers or the field model. The full empty-kernel replay including the closed example checked 8,894 declarations and 6,951 theorems. The [inventory](../verification/bsd-tail/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors for the general proof. Lean still supplies types, propositions, binding, quantification over predicates, reduction and kernel checking.

The [five evidence tests](test_tail.py), [five finite checks](readings.py) and 481 earlier regression tests passed.
