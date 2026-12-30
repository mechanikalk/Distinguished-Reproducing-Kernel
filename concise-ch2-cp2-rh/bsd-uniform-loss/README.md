# Which choices affect the signed totals?

The general [internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open. The equation fixes the coefficient and its signed totals at each depth. A negative entry at any depth forces a quantitative amount of cancellation at **every earlier depth**, with an explicit cutoff. The amount still to cancel depends on the size of the absolute total.

## Trace the two readings back to the datum

[The input](../polarization/RHPolarSelection.lean#L46) gives a relation, a positive entry and two return equalities. [bul_return](BUlReturn.lean#L72) uses exactly those domains. It proves [BUlResult](BUlReturn.lean#L23) before applying the recording rule. [bul_model](BUlModel.lean#L21) witnesses the conclusion on the closed solution. No additional geometric object, family of weights or identification with an external order enters the proof.

The choice of **question** matters. The datum lets us read the difference $x^3+Ax+B-y^2$ at any pair of rational rows. The short equation, closure under lines, local count and test for growth are the readings specified in the existing target. We have no theorem saying these are the only possible questions about that difference.

For fixed $A,B$ there is much less freedom within the question.

* [bu_detect](../bsd-general/BUDetect.lean#L21) tests a single rational pair at all the qualifying primes. It requires the same pair throughout. [BUFree](../bsd-general/BUSpan.lean#L41) asks for strict descent inside the span of an actual point. [BUIndependent](../bsd-general/BUChain.lean#L26) counts successive free enlargements.
* [bu_mask](../bsd-general/BUMask.lean#L25), [bu_count](../bsd-general/BUCount.lean#L43) and [bu_unique](../bsd-general/BUData.lean#L45) fix the mask, passing cell counts and coefficient $F$ up to row agreement. The grid counts all passing cells at each prime. This operation drops the identity of any particular rational pair.
* [bu_reading](../bsd-general/BUReading.lean#L35) supplies every divisor pass. [bo_replace](../bsd-order/BOThin.lean#L50) proves that the existential reading in BOFades can be tested on **any** representative of that depth. Exact double totals even recover the depth. The growth test only compares those totals with a quadratic scale on a tail.

### Which conjunctions already hold?

The [statement review](review_uniform_loss.py) follows the bodies of definitions and the types of theorems in the [replayed inventory](../verification/bsd-uniform-loss/review.txt). It separately checks dependencies of proofs. The two definitions share [BUError](../bsd-general/BUGrid.lean#L18) within the RH namespace. Here are the restrictions on the most relevant joint conclusions.

| Proof | What it requires and gives |
| --- | --- |
| [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) and [bsx_joint](../bsd-span-tests/BSxJoint.lean#L23) | Their joint witnesses are equivalent to independence **and** fading. Either implication between the two readings would still need a way of obtaining the joint witness from one side alone. |
| [bmd_rank](../bsd-depth-mass/BMdRank.lean#L40) and [bws_rank](../bsd-depth-signs/BWsRank.lean#L47) | Both start with fading. The runs characterizing independence still require point witnesses. |
| [bcn_pick](../bsd-center/BCnMark.lean#L57) and [bsp_pick](../bsd-spacing/BSpSame.lean#L80) | Independence supplies marks and column tests. In [BSpMarked](../bsd-spacing/BSpSame.lean#L62) the assertion about further fading is an implication with a fading hypothesis. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) and [bam_joint](../bsd-amplification/BAmJoint.lean#L25) | From independent points one gets tests equivalent to fading. An equivalence between growth tests leaves their truth to prove. |
| [bex_checks](../bsd-excursion/BExChecks.lean#L40) | With the stated reach condition the simultaneous checks at every positive depth recover the **first** direction. Repeated observations need not extend a chain. |
| [bjt_pair](../bsd-prime-recovery/BJtPair.lean#L34) | The prime recovery argument already takes independence at the next depth as input. |
| [bqt_pair](../bsd-prime-positions/BQtPair.lean) | The $2^i$ new cells at one insertion give alternative representatives of the same enlarged span. Counting every cell as a new direction would count one insertion many times. |

For the exact missing implications see [bu_step](../bsd-general/BUClaim.lean#L37). At depth zero the empty chain always exists. One must show that the original double total is small for every allowed equation. At each further step one must show that the next divisor pass is small exactly when the chain can grow. Neither step asks for identification with an external object.

## What one sign forces

Write $G=D^iF$ for the original coefficient after $i$ divisor passes. For a positive endpoint $M$, the existing [loss](../bsd-cancellation/BClLate.lean#L21) is

$$
T_G(M)=\sum_{j=1}^M(M+1-j)G(j),\qquad
A_G(M)=T_{|G|}(M),\qquad C_G(M)=A_G(M)-|T_G(M)|.
$$

Suppose $G(d)<0$. For **each** $j\le i$ and $H=D^jF$, [bul_down](BUlDown.lean#L30) gives $a\mid d$ with $H(a)<0$. Otherwise each contribution to the later divisor scan at $d$ would be nonnegative. Put $q=2$ if $j=0$ and $q=3$ otherwise. Then [bul_band](BUlBand.lean#L32) gives, for every positive integer $L$,

$$
M\ \ge\ 2d\bigl(2d(hd+1)L\bigr)^q
\quad\Longrightarrow\quad
C_H(M)\ \ge\ LM .
$$

The [cutoff](BUlBound.lean#L22) uses the original $d$ even if the negative divisor $a$ changes with $j$. [Monotonicity](BUlBound.lean#L40) justifies that replacement. The same cubic cutoff works at all positive depths through $i$. The earlier [bng_growth](../bsd-negative/BNgGrowth.lean#L24) supplied an unspecified tail at each rate and quadratic lower bounds at arbitrarily late peaks. The new formula gives a rate at **every** sufficiently late endpoint. In ordinary notation, choosing the largest permitted $L$ gives lower bounds of order $M^{3/2}$ at depth zero and $M^{4/3}$ at positive depths for fixed $h,d$. The Lean statement uses only count rows.

### Why choices of prime powers cannot double-count an input

1. At a retained prime, [two consecutive entries](BUlLive.lean#L22) of the original column cannot both vanish. The recurrence would run back to a blank unit. At positive depth [three successive zeros](BUlLive.lean#L48) would force a zero on the strictly positive omitted column at the same exponent.
2. For each full prime power $p^b$ in an input $n$ coprime to $h$, use any nonzero position $p^k$ with $q(b-1)<k\le qb$. Combine the positions by [multiplicativity on the same layer](BUlImage.lean#L22). The resulting $m$ has $H(m)\ne0$ and $m\mid n^q$.
3. [bul_digit](BUlDigit.lean#L21) and [bul_join](BUlRoot.lean#L45) show that if $m\mid x^q$ then $n\mid x$ for every positive $x$. Thus [any common output recovers the same input](BUlRoot.lean#L27). Two different outputs may still represent one input.
4. Apply this to $n=hda+1$ for $1\le a\le x$. [bul_pack](BUlPack.lean#L22) gives a first sum of magnitudes of at least $x$ on indices coprime to $d$ through $N=((hd+1)x)^q$. This part holds without any negative entry or point hypothesis.
5. [bul_mass](BUlRate.lean#L21) counts that prefix in the next $N$ sums. [The original sign pairing](../bsd-negative/BNgRough.lean#L97) uses $G(dj)=G(d)G(j)$ when $d,j$ are coprime. With $x=2dL$ the loss is already at least $2dLN$ by $2dN$. [bul_rate](BUlRate.lean#L47) uses [persistence of the rate](../bsd-negative/BNgLinear.lean#L82) at all later endpoints.

### Does a filter introduce another coefficient?

There are two distinct operations in the proof. [bmag_pack](../bsd-magnitude/BMagPack.lean#L52) uses [BFsKeep](../bsd-finite-support/BFsBase.lean#L20) to split one selected row from its complement during induction. It adds the two sums back together. This use of BFsKeep has no prime exclusion parameter. Separately [bul_pack](BUlPack.lean#L22) bounds the prefix restricted to indices coprime to $d$. This restriction makes the multiplication rule at $d$ applicable. [bul_rate](BUlRate.lean#L47) and [bul_bound](BUlApply.lean#L20) conclude a bound on the full loss of the original layer. There is no choice of a new coefficient to fit the growth test.

## Where the negative entry comes from

* **Finite test at depth zero.** If the original entries are all nonnegative through $n^2$ and $n$ is coprime to $h$, then [bul_square](BUlSquare.lean#L22) proves $F(n)^2\ge n$. For positive $x$ with $l^2\le x$, put $n=2(h+1)x$ and $m=2n$. [bul_test](BUlTest.lean#L33) proves the disjunction $|T_F(m)|\ge nlx$ or there is a negative $F(d)$ with $d\le m^2$ supplying the bound above. The first alternative comes from [the $x$ positions](BUlLarge.lean#L24) $h(x+j)+1$ for $1\le j\le x$. For example, setting $l=8(h+1)$ makes $nlx=m^2$. A single strict shortfall at this scale forces the second alternative.
* **A thin layer.** For any prescribed finite prime exclusion, [bul_thin](BUlBand.lean#L55) produces a retained $p$ outside it with $G(p^k)<0$ for a positive $k$. The same $d=p^k$ works through this depth. This clause uses thinness.
* **Either coefficient zero.** When $A=0$ or $B=0$ and the mask is nonzero, [bul_axis](BUlAxis.lean#L21) gives one retained square $p^2$ with negative values at every depth through any prescribed $J\ge2$. This clause uses the existing axis selection and needs no growth hypothesis.
* **An actual free insertion.** [bul_face](BUlCommon.lean#L49) fixes the two corner sets of the insertion before the choice of prime. Both preceding prime statements hold with the full [face test](../bsd-prime-positions/BQtFace.lean#L23) imposed on that very prime. The [public theorem](BUlReturn.lean#L50) supplies the pair for every allowed insertion. It does not manufacture an insertion from a negative entry.

## Read the two signs separately

For $y^2=x^3-x$, the original entries at $1,2,5,10$ are $1,0,-2,0$. The first divisor pass gives $-1$ at 10. The earlier negative witness occurs at its divisor 5. Requiring a negative value at the very same index would have excluded this example.

The [finite checks](readings.py) give these totals at $M=1000$ on the same equation.

| Depth | $G(5)$ | $G(25)$ | $T_G(M)$ | $A_G(M)$ | $C_G(M)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | −2 | −1 | 2,432 | 1,330,128 | 1,327,696 |
| 1 | −1 | −2 | 441,832 | 2,966,900 | 2,525,068 |
| 2 | 0 | −2 | 2,939,628 | 6,483,016 | 3,543,388 |
| 3 | 1 | −1 | 11,685,510 | 16,842,940 | 5,157,430 |
| 4 | 2 | 1 | 35,689,146 | 42,348,246 | 6,659,100 |

Loss and the absolute value of the signed remainder can grow together. [BOThin](../bsd-order/BOThin.lean#L20) needs $A_G(M)-C_G(M)=o(M^2)$. A lower bound on $C_G$ by itself leaves the difference uncontrolled. The table establishes no asymptotic claim. The [readings log](../verification/bsd-uniform-loss/readings.txt) reports full scans through 1,000 for six curves and four much larger cutoffs checked by disjoint contributions to both signs. The latter are lower bounds only.

## Verification

From the project root with the shared guard and predecessor cache available, run

~~~sh
python3 -B bsd-uniform-loss/check_uniform_loss.py --build
python3 -B bsd-uniform-loss/replay_checked.py
python3 -B bsd-uniform-loss/test_uniform_loss.py
python3 -B bsd-uniform-loss/review_uniform_loss.py
python3 -B bsd-uniform-loss/readings.py
~~~

The [guarded build](../verification/bsd-uniform-loss/build.txt) compiled 19 new modules. The 31 theorems and eight definitions reported no axioms. The [replay](../verification/bsd-uniform-loss/replay.txt) verified 2,059 compiled modules, checked all three binder domains against polar_select, replayed 11,279 declarations in an empty kernel, and rejected a corrupted bul_return. It recorded 8,936 theorem statements. The general theorem uses 6,495 theorems and no Lean natural numbers or concrete field model. The closed witness uses the existing model. The [inventory](../verification/bsd-uniform-loss/summary.json) records the 82 inherited host declarations, 14 project primitives and 13 generated recursors in the general proof. Lean still supplies the host logic, reduction and kernel check.

The [datum and thermal audits](../verification/bsd-uniform-loss/audit.txt) include 141 tests and byte comparisons of the three locked source files with commit `4fe8bb34e`. All 17 [package tests](../verification/bsd-uniform-loss/tests.txt) check the entire inherited inventory, joint quantifiers, missing dependencies and attempted premise changes. In particular the proofs of bul_bound, bul_band, bul_axis and bul_test use BUError and BUHit without BUPoint, BUFree, BUIndependent, BOThin or BOFades in their dependencies. The proof of bul_face also reaches BUPoint through the actual free insertion. This separation identifies which parts use which hypotheses. It does not rule out a future proof of the equality.
