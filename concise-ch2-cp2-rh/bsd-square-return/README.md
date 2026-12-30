# What does one signed total determine?

[The internal rank equality](../bsd-general/BUClaim.lean#L20) remains open. The starting point of [bsq_return](BSqReturn.lean#L75) is the input of [polar_select](../polarization/RHPolarSelection.lean#L46). The proof constructs [BSqResult](BSqReturn.lean#L24) on its selected solution before applying the membership rule. It retains the [previous result](../bsd-gate-balance/BGbReturn.lean).

## Which choices can change the answer?

Fix one integral equation, its nonzero mask and a depth. The original question specifies the cubic, the line closure, the divisor pass and the size test. The bare input contains none of those definitions. Once specified, the mask is [unique up to row agreement](../bsd-general/BUMask.lean#L25). [BUReading](../bsd-general/BUReading.lean#L20) gives the prime count, the coefficient row and all successive totals on that same equation. It also says that two such complete total rows agree precisely at equal depths.

The identification closest to the datum is already proved in [bb_section](../bsd-block/BBSection.lean#L24). Evaluate the two selected tables on **one** row with coordinates $(x-1,y)$. The first compact reading gives $x^3$. The transverse reading and the reciprocal partner give $(1+y)^3$ and $(1-y)^3$, including the blank case. The [midpoint calculation](../bsd-block/BBImage.lean#L42) reads

$
\frac{(1+y)^3+(1-y)^3}{2}=1+3y^2.
$

Thus the two tables recover the same signed difference $z=x^3+Ax+B-y^2$. [BBProjection](../bsd-block/BBProjection.lean#L22) uses that very section for both rational points and prime grid hits. Both tests can use one frame and one projection.

[biv_joint](../bsd-inversion/BIvJoint.lean#L47) tests the possible extra freedom directly. Give a second [signed row](../bsd-order/BOData.lean#L19) the same [prime relations](../bsd-block/BBUnique.lean#L17) and unit value one. The theorem supplies agreement with the original row. It also supplies the original row as a witness, so these conditions can all hold at once. At the same depth the two presentations give identical totals at every endpoint and preserve both the selection test and fading. Changing representatives cannot settle the equality.

Three different restrictions enter the proof.

* **A point** has zero difference $x^3+Ax+B-y^2$ at a fixed rational pair. The [earlier detection theorem](../bsd-general/BUDetect.lean#L21) tests the same pair across primes. Here one endpoint tests every list inside every box that fits one prime, provided the true grid count passes there.
* **A direction** must pass [BUFree](../bsd-general/BUSpan.lean#L41) over the family already obtained. Each new position in the enlarged span must admit a further strict descent above the old family. This requirement comes directly from [BUChain](../bsd-general/BUChain.lean#L20). Counting a fresh cell alone loses the comparison with that family.
* **Fading** requires the [signed size bound](../bsd-order/BOThin.lean#L20) for every precision and every sufficiently late endpoint. The proofs below distinguish arbitrarily late successes from success on a whole tail.

A list, its order of insertion, and the prime at which it is observed give ways to test these conditions. They supply no tunable coefficient. In particular, [bgb_collapse](../bsd-gate-balance/BGbCollapse.lean#L22) shows that removing any list of distinct actual points and adding its length back leaves the count unchanged.

The difference is visible on a single nonsingular equation. [BRootResult](../bsd-long/selection/BRootReturn.lean#L22) supplies a free point at $x=-7/4$ and a [nonfree root](../bsd-long/selection/BRootZero.lean#L58) at $x=-2$ on $y^2=x^3+8$. At $p=5$, using ordinates $13/8$ and $0$, the removed cell indices are 8 and 4. Either removal leaves four affine hits. The remaining index sums are 56 and 60. [broot_pair](../bsd-long/selection/BRootMark.lean#L37) proves the count agreement and position disagreement outside a finite support. A count cannot decide whether the **specified** point is free. The goal asks whether **some** free chain exists.

## Reading every list at the same endpoint

Let $F$ be the original **BUCoeff**, $G=D^i F$ for the existing divisor pass $D$, and $j=i+1$. For a retained prime $p$ write $N$ for its projective count, $q=(p-1)^i$ and $v=p^j$. Split $G$ into the powers of $p$ (including 1) and their complement. Apply $D$ to each part and take its double running sum. Write $X(n)$ and $Y(n)$ for the two answers. Then the original total is $T(n)=X(n)+Y(n)$. Put $U(n)=n(n+1)/2$.

[BSqCheck](BSqBase.lean#L20) at the inherited precision eight reads

$$
8\,|uY(n)+vU(n)|\ \leq\ U(n).
$$

For a list of $k$ distinct pairs let $a$ count the remaining affine hits, $s$ be their index sum and $\ell$ count the marked hits. The [original scan](../bsd-tail/BARead.lean#L20) gives both $a$ and $s$. We have $a+1+\ell=N$ and $\ell\leq k$. [BSqAt](BSqBase.lean#L27) retains $s$ and tests $u=(a+1+k)q$. The grid supplies $s$ separately. The signed inequality uses only the count.

Suppose the true $u=Nq$ passes at a positive $n$. [bsq_dual](BSqRead.lean#L34) compares two proposed counts at exactly this $n$. Since $Nq\leq 3v$, the two error bounds force agreement. Hence $k=\ell$. By [bsq_points](BSqPoints.lean#L21) a list passes with a specified $s$ exactly when all its pairs are points and $s$ is their actual remaining index sum. This holds simultaneously for [every list](../bsd-cell-return/BCeMarks.lean#L22) in every box containing $A,B$ and satisfying [the width test](../bsd-cell-return/BCeWide.lean#L22) at $p$.

Take two fresh true insertions into the **same** earlier list. They remove one hit each. Their new index sums agree exactly when the two inserted pairs agree coordinate by coordinate, up to row agreement. [bsq_position](BSqPosition.lean#L53) proves this even when the earlier list includes misses. [BSqFace](BSqFace.lean#L22) combines the point and insertion comparisons. This does not identify arbitrary lists from two aggregates. See the [two triples on one cubic](../bsd-prime-positions/README.md#L24).

For example, on $y^2=x^3-x+1$ at $p=5$, $j=1$, $n=36$, we get $N=8$, $Y=-407$ and $U=666$. The cleared error is $8\,|8(-407)+5(666)|=592\leq666$. Exactly the 64 subsets of the six true pairs pass among the 512 subsets of the radius-one box.

Keep $p=5$ and $j=1$ fixed and move to $n=121$. Now $Y=-4119$ and $U=7381$. The true multiplier gives $31624>7381$. Marking the single false pair $(0,0)$ removes no hit and increases the proposed multiplier to 9, giving $1328\leq7381$. Exactly the 192 subsets containing one false pair pass. This is why [bsq_points](BSqPoints.lean#L21) starts by testing the true count at the same endpoint. These are finite checks on lists. They make no claim of a free trial or an eventual estimate.

## Which squares have to work?

[bsq_recur](BSqReturnGrid.lean#L23) assumes fading at some depth $l\geq j$. At each retained prime there are arbitrarily late squares at depth $j$ where the simultaneous conclusion holds. [bsq_windows](BSqWindows.lean#L22) obtains a square inside each sufficiently long [interval of small totals](../bsd-windows/BWnFlat.lean#L88). [bsq_earlier](BSqEarlier.lean#L69) applies the prime-power estimate at that very square.

[bsq_exact](BSqReturnGrid.lean#L44) proves a stronger condition equivalent to fading **at $j$**. For every retained prime, every sufficiently late square must give the simultaneous conclusion. The bound on the square root may depend on the prime. The converse only needs the empty list at arbitrarily large primes with eligible boxes. The [square estimate](../bsd-windows/BWnSquare.lean#L29) then controls the intervening endpoints.

The order of quantifiers across primes matters. Suppose a single nonnegative multiplier $u$ works at **every consecutive endpoint** from $b$ on. Then [bsq_cutoff](BSqCutoff.lean#L23) forces $p^j \leq 2(b+2)^2$.

At a power of two $n$, the part of the divisor pass supported on powers of the retained prime contributes exactly the unit. Two already divides the mask. [bsq_omit](BSqOmit.lean#L21) gives $\Delta^2 Y(n)\geq0$. The three bounds at $n-2,n-1,n$ and $\Delta^2 U(n)=1$ give

$$
8v\leq 8(u\Delta^2 Y(n)+v)\leq 4n^2.
$$

[bsq_twice](BSqDifference.lean#L56) proves $2v\leq n^2$. [bsq_bracket](BSqBracket.lean#L21) supplies such an $n$ between $b+2$ and $2(b+2)$. Hence [bsq_late](BSqLate.lean#L21) excludes any common cutoff for these tails at unbounded retained primes, even if each prime chooses its own multiplier. The argument needs consecutive endpoints and the same multiplier on the three readings. It leaves open what one can force using squares alone or changing the multiplier within a triple.

## What the conjunction proves

[BSqTrials](BSqRank.lean#L22) fixes one prime, a length $k$, the two powers at that prime and a cutoff. At each later square one may choose the box, list, span and remaining index sum afresh. The [trial rule](../bsd-cell-return/BCeTrial.lean#L21) requires freedom at each insertion. It leaves the ordinates unverified.

1. [bsq_reverse](BSqReverse.lean#L22) proves fading at $j$ from successful tests at all sufficiently late squares for arbitrarily large retained primes. The proof needs the count split and $\ell\leq k$. It uses no free span. The [estimate](BSqEstimate.lean#L21) works at each endpoint after fixing the prime. Its bound on $(a+1+k)|T(n)|$ is a fixed multiple of $n^2$ independent of the changing list. The factor $a+1+k\geq N$ grows with the prime.
2. [bsq_rank](BSqRank.lean#L32) uses just **one** such prime with trials, together with fading at **any** $l\geq j$. Choose a recurring true square beyond the cutoff. Its trial must consist entirely of actual points. [bce_restore](../bsd-cell-return/BCeTrial.lean) restores the original point chain on the same family.
3. [bsq_joint](BSqJoint.lean#L23) combines these implications. For the converse a single actual chain gives the same list at all late squares, once the prime is sufficiently wide.

For every $k$ and every positive $j$ this yields

$$
\text{trials at arbitrarily large retained primes}
\ \Longleftrightarrow\
\mathrm{BUIndependent}(k)\ \land\ \mathrm{BOFades}(F,j).
$$

### Can the old results supply the missing conjunct?

[bce_uniform](../bsd-cell-return/BCeRank.lean#L22) already supplies one fixed box, span and list from independence. Its fit holds at every retained wide prime at **every** depth. [bce_pick](../bsd-cell-return/BCeTrial.lean#L57) restores the actual selection from the fit. For any actual list in the box, [bsq_sum](BSqRead.lean#L20) together with the [marked hit count](../bsd-gate-balance/BGbList.lean) gives $a+1+k=N$, including at endpoints where the inequality fails. Thus the fixed list and the empty list demand exactly the same numerical inequality. The fit resolves the point question. To infer fading one still needs the eventual estimate.

In the other direction [bsq_exact](BSqReturnGrid.lean#L44) tests all lists but never selects a free span. Even an unverified trial already entails [double-negated independence](../bsd-cell-return/BCeFreedom.lean). [bhs_rank](../bsd-harmonic-sign/BHsDetect.lean#L51) characterizes independence by existence of a rational trial whose span excludes a fixed row outside the axis. No such trial has been derived from fading here.

At $k=j$ the right hand side above is a conjunction. The [original question](../bsd-general/BUClaim.lean#L26) asks for an equivalence between its two parts. Both successor implications in [bu_step](../bsd-general/BUClaim.lean#L37) remain open. Its initial obligation is fading of $F$ at depth zero.

## Audit of the joint statements

The [definition of the cubic difference](../bsd-general/BUGrid.lean#L18) is the one shared definition in the RH namespace reached from **BUIndependent** and from **BOFades** with **BUCoeff**. They also share the underlying row operations. [BUPoint](../bsd-general/BULine.lean#L19) takes the zero difference at a fixed rational pair. [BUHit](../bsd-general/BUGrid.lean#L24) takes divisibility at a grid cell. [BULocal](../bsd-general/BULocal.lean#L21) uses the resulting count. The index sum helps identify an insertion, but it never changes that local coefficient.

The [review](../verification/bsd-square-return/review.txt#L28) follows definition bodies and theorem types, separately from proof terms. It finds 187 statements involving both **BUIndependent** and **BOThin**. The table covers all 25 whose dependencies contain no earlier such joint statement. The counts describe the verified closure. Other implications may still follow from these results.

| Declaration | What must hold together |
| --- | --- |
| [BUClaim](../bsd-general/BUClaim.lean#L20) | This is the definition of the requested equivalence for one equation. |
| [BIvJoint](../bsd-inversion/BIvJoint.lean#L24), [BLCompare](../bsd-affine/BLCompare.lean#L22), [BGdSame](../bsd-grids/BGdSame.lean#L25) | Normalization fixes the row. The two answers have separate tests or are carried to an equation with the same readings. This preserves each answer separately. |
| [BBLayer](../bsd-block/BBLayer.lean#L33) | Independence gives growth of the weights at products. Fading is equivalent to a bound on the middle sum. The two conditions concern different quantities. |
| [BPoEight](../bsd-poles/BPoEight.lean#L32), [BInSeed](../bsd-intersections/BInSeed.lean#L20), [BClPair](../bsd-cancellation/BClPair.lean#L38) | These specialize to $y^2=x^3+8$. There is a free point, and there are exact tests or transfers of growth. The free point and a root even give equal remaining counts and different position sums. |
| [BSpTest](../bsd-spacing/BSpTest.lean#L22), [bsp_pick](../bsd-spacing/BSpSame.lean#L80) | Independence gives marked columns. The second clause of [BSpMarked](../bsd-spacing/BSpSame.lean#L62) assumes fading. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43), [bcn_pick](../bsd-center/BCnMark.lean#L57), [bex_checks](../bsd-excursion/BExChecks.lean#L40) | The sample compares fading with a bound on a mesh. Having that equivalence leaves the mesh bound to prove. A single independent direction already supplies lists at every positive length. |
| [bam_joint](../bsd-amplification/BAmJoint.lean#L25), [bjt_pair](../bsd-prime-recovery/BJtPair.lean#L34) | One extension supplies simultaneous positions and prime readings. The growth clauses compare two tests for fading, including at the same depth after restricting the row to multiples. |
| [bge_rank](../bsd-grid-rate/BGeRank.lean#L21) | The rate is for the part supported on powers of one prime. The remaining indices are precisely the other part of the total. |
| [bmd_rank](../bsd-depth-mass/BMdRank.lean#L40), [bws_rank](../bsd-depth-signs/BWsRank.lean#L47) | Both take fading as a hypothesis and give equivalent tests for independence. |
| [bgb_rank](../bsd-gate-balance/BGbRank.lean#L33), [bgb_zero](../bsd-gate-balance/BGbRank.lean#L59) | The proposed bound includes the complement of the marked cells. It detects fading together with the presence or absence of a first independent direction. |
| [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33), [bsx_joint](../bsd-span-tests/BSxJoint.lean#L23), [bgb_joint](../bsd-gate-balance/BGbJoint.lean#L41), [bsq_joint](BSqJoint.lean#L23) | Each common witness is equivalent to a conjunction. Building it from either property alone would be a further implication. |
| [bsq_rank](BSqRank.lean#L32) | Fading at a possibly later depth and successful trials at one prime suffice. The span test enters through the trials. |

The [ten theorem types](../verification/bsd-square-return/review.txt#L283) that directly mention the universal question each give a reduction. The [advance comparison](../bsd-gate-balance/README.md#L83) examines the five places where the successor version first meets thinness.

## Reproduction

From the compact-dual root, using the shared guard, run

~~~sh
python3 -B bsd-square-return/check_square_return.py --build
python3 -B bsd-square-return/replay_checked.py
python3 -B bsd-square-return/check_square_return.py --inventory
python3 -B bsd-square-return/test_square_return.py -v
python3 -B bsd-square-return/review_square_return.py
python3 -B bsd-square-return/readings.py
~~~

The [checker](check_square_return.py) pins the preceding proof and checks the direct dependencies and exclusions. The [review](review_square_return.py) inspects enclosing definitions and theorem types separately from the proofs. The [integer examples](readings.py) supply no data to Lean. The general proof uses the logical rules of the locked Lean input. The separate [closed example](BSqModel.lean#L21) uses the existing tower indexed by Nat.

## Verification on this checkout

The [guarded build](../verification/bsd-square-return/build.txt) completed 19 new modules with 33 distinct declarations reporting no axioms. The [fresh replay](../verification/bsd-square-return/replay.txt) checked the three input domains against **polar_select**, replayed 11,528 declarations from an empty kernel and rejected a corrupted proof. The general theorem reaches 8,276 declarations and 6,700 theorems without Nat or the concrete tower. The [inventory](../verification/bsd-square-return/summary.json) records 9,141 theorem statements across the general proof and closed example. The [datum and thermal checks](../verification/bsd-square-return/audit.txt) and all [17 package tests](../verification/bsd-square-return/tests.txt) passed. The review test checks that the table links to exactly the 25 first comparisons in the replayed graph. It checks coverage, leaving the mathematical reading of each statement to inspection.

[The finite checks](../verification/bsd-square-return/readings.txt) examined 761,856 lists at 1,488 square observations. At 40 observations the true count passed. At 17 further observations some list with false marks passed while all genuine lists failed. There were also 432 checks of consecutive triples ending at powers of two.
