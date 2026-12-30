# What one prime can tell us about the signed total

**[The general internal equality](../bsd-general/BUClaim.lean#L26) remains open.** At a fixed depth the surviving cell count fixes the signed correction. The position of the mark can change while every corrected total stays the same. The span condition still matters.

[BMvResult](BMvReturn.lean#L22) collects the conclusions for the same solution that supplies [BPgResult](../bsd-prime-growth/BPgReturn.lean#L24). [bmv_return](BMvReturn.lean#L78) starts with the three inputs of [polar_select](../polarization/RHPolarSelection.lean#L46). It proves the result before recording it. [bmv_model](BMvModel.lean#L21) provides the closed instance. The origin, unit, equation, original mask and depth are shared by both sides of each comparison.

## Review of the original conjunctions

* [biv_joint](../bsd-inversion/BIvJoint.lean#L47) already fixes both tests on the same representation. [bcl_forced](../bsd-cancellation/BClForced.lean#L60) keeps the signed total and its cancellation unchanged across the allowed choices. An independently chosen growth sequence would give the proof extra freedom. Neither theorem needs one.
* [bin_cross](../bsd-intersections/BInCross.lean#L30) constrains intersections at consecutive denominator layers. [bsg_meet](../bsd-signal/BSgMeet.lean) tests every challenger in the enlarged span. This last quantifier is essential when [bpy_chain](../bsd-paired-powers/BPySteps.lean#L79) extracts independence.
* [bmd_rank](../bsd-depth-mass/BMdRank.lean#L40) and [bws_rank](../bsd-depth-signs/BWsRank.lean#L47) both take fading as a hypothesis. [bpg_forced](../bsd-prime-growth/BPgForced.lean#L24) takes fading at two depths to constrain the remaining contributions. None of these statements supplies fading from an independent chain.
* The [ten theorem statements directly mentioning BUBSD](../verification/bsd-moving-prime/review.txt#L214) in the replayed graph are equivalences. The [proof dependencies](../verification/bsd-moving-prime/review.txt#L465) separate the change bound from the rank and fading predicates. The search concerns this proof graph. Another argument from the same datum may exist.

## What gets lost when we keep only counts

On $y^2=x^3+8$, the earlier [two-point example](../bsd-cancellation/README.md) has a free point with abscissa $-7/4$ and a dependent point $(-2,0)$. [bmv_pair_read](BMvPair.lean#L39) proves that for every prescribed finite prime exclusion there is one retained prime where the two one-point markings have different position sums and equal surviving counts. On that same prime and depth-one layer, at **every positive endpoint**, the corrected signed readings exist and agree for all possible output representatives. This statement concerns the readings defined below. It does not say the dependent point passes the full span test. A curve can have both kinds of point.

Here is the exact calculation. For the coefficient $F$ supplied by the equation and mask, put $G=D^i F$, with $D$ the existing divisor scan. Write

$$
T_G(N)=\sum_{m=1}^N (N+1-m)G(m),\qquad
A_p(G;N)=\sum_{pm\le N,\ m\ge1}(N+1-pm)G(m).
$$

For a retained prime $p$, write $a_p=F(p)$. If $i$ insertions in [one actual run](../bsd-paired-powers/BPySteps.lean#L43) leave $c$ affine cells, [bmv_trace](BMvCells.lean#L39) proves

$$
c+i+a_p=p.
$$

[BMvRead](BMvCells.lean#L22) uses the surviving count and the original scan to read

$$
U_p(N)=T_G(N)+p A_{p^2}(G;N)-(p-c-i) A_p(G;N).
$$

* [bmv_read](BMvRead.lean#L56) proves this gives exactly the double total after omitting $p$ **before** the $i$ divisor passes. Any presentation of that layer gives the same reading. There is no extra coefficient to fit.
* [bmv_exchange](BMvExchange.lean#L21) proves that equal surviving counts suffice to exchange marks at every endpoint. Conversely, if $G(1)=1$, then $A_p(G;p)=1$. [bmv_identify](BMvExchange.lean#L35) proves that a common output at $N=p$ already forces equal counts. These two arguments need no independence premise.
* [bmv_from](BMvRead.lean#L21) only needs the count equation. For any fixed list of distinct signed points of length $i$, the earlier [bsp_marked](../bsd-spacing/BSpMarked.lean#L28) supplies $c+G(p)=p$ and $a_p+i=G(p)$ outside one finite exclusion. Thus for two such lists one can take the union of their exclusions and apply the same count calculation to both. The number of marks alone cannot certify freedom.

## How much an omission can change

[bmv_gap](BMvBase.lean#L50) chooses positive counts $d,s,t$, with $s=d+1$, **before** any depth or endpoint is chosen. Each prime $p\nmid t$ is retained by the original mask and satisfies $s(|a_p|+1)\le dp$. [bmv_saving](BMvSaving.lean#L22) derives this from the existing prime bound and a finite exclusion.

[bmv_change](BMvChange.lean#L23) proves the following for all those primes at all depths. If $k|T_G(m)|\le r m^2$ for every $m<N$, then

$$
s k |T_G(N)-U_p(N)|\le d r N^2.
$$

There is no assumed bound at $N$. The proof uses the two strides at earlier endpoints. In particular, a peak at $N$ that exceeds all earlier normalized magnitudes cannot disappear under such an omission. Lean uses counts and cross multiplication throughout.

## Where the quantifiers matter

[bmv_equiv](BMvTest.lean#L22) proves the equivalence of three tests on the original coefficient at depth $i$.

| Test | What must hold for each $k>0$ |
|---|---|
| [BOFades](../bsd-order/BOThin.lean) | Eventually $k\lvert T_G(N)\rvert\le N^2$ at every positive endpoint. |
| [BMvSome](BMvBase.lean#L35) | For every $b$, eventually each positive $N$ admits one prime $p\nmid t$ with $bp\le N$ and $k\lvert U_p(N)\rvert\le N^2$. The prime may change at each endpoint. |
| [BMvAll](BMvBase.lean#L42) | A single $b$ works for every retained prime and every positive $N\ge bp$, giving $k\lvert U_p(N)\rvert\le N^2$. |

The earlier [fixed finite omission](../bsd-omission/README.md) allowed the cutoff to depend on the prime. The new estimate lets us choose the cutoff first. In [bmv_mixed](BMvMixed.lean#L23) the second stride may still read a finite initial part. For large primes the factor $p$ absorbs its cost. For the finitely many smaller primes a larger common cutoff suffices. In the reverse direction [bmv_hold](BMvChange.lean#L46) propagates an initial bound, then [bmv_reverse](BMvReverse.lean) decreases the radius by induction. Every step returns to the same $G$.

## Which conjunction Lean proves

[BMvMeet](BMvMeet.lean#L23) asks, for each precision at every sufficiently large endpoint, for a single $p\nmid t$ with $p^2\le N$ that supports the whole insertion run and gives a small corrected reading from that run. [bmv_meet](BMvMeet.lean#L33) proves

$$
\mathrm{BMvMeet}\quad\Longleftrightarrow\quad
\mathrm{BUIndependent}\ \land\ \mathrm{BOFades}.
$$

From a successful run, [bpy_chain](../bsd-paired-powers/BPySteps.lean#L79) uses the challenger condition to recover the chain. For any $b$, once $N\ge b^2$ and $N\ge p^2$, we get $bp\le N$. The same runs therefore supply BMvSome. Conversely a chain gives runs outside one finite exclusion and fading supplies BMvAll, so one prime can serve both requirements.

To get the requested equality it remains to derive the small readings from independence alone and to construct a run from fading alone. Already at depth zero the empty chain exists, so that case requires a proof of fading with no rank hypothesis. The bound on a **difference** does not supply that initial cancellation.

## Reproduce the checks

From the parent directory run the following with the shared Lean guard.

~~~sh
python3 -B bsd-moving-prime/check_moving_prime.py --build
python3 -B bsd-moving-prime/replay_checked.py
python3 -B bsd-moving-prime/check_moving_prime.py --inventory
python3 -B bsd-moving-prime/test_moving_prime.py -v
python3 -B bsd-moving-prime/review_moving_prime.py
python3 -B bsd-moving-prime/readings.py
~~~

The replay needs the local compiler, flags, preparation patch, pinned sources and built objects. The [finite diagnostics](../verification/bsd-moving-prime/readings.txt) compare 5,958,000 signed endpoint identities on four equations through depth eight and endpoint 1,000. The illustrative bound $4(|a_p|+1)\le 3p$ holds for 660 of the 662 retained equation-prime pairs, giving 5,940,000 comparisons with earlier endpoints. The finite cell checks only remove distinct local cells. Lean consumes none of these diagnostics.

The [guarded build](../verification/bsd-moving-prime/build.txt) checked four increments, covering all 22 new modules and all 40 axiom reports. The [fresh replay](../verification/bsd-moving-prime/replay.txt) checked the hashes of 1,926 compiled modules and the three input domains against polar_select. It replayed 11,035 declarations in an empty kernel, recorded 8,734 theorem statements and rejected a corrupted bmv_return. The general proof has 6,293 theorems and uses no Lean Nat or field model. The separate closed model uses the existing concrete tower. The [inventory](../verification/bsd-moving-prime/summary.json) records the inherited foundation. All [14 package tests](../verification/bsd-moving-prime/tests.txt) and the [datum and thermal checks](../verification/bsd-moving-prime/audit.txt) passed.
