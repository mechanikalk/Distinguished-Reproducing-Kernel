# What survives removing the marked cells?

The full [internal equality](../bsd-general/BUClaim.lean#L26) remains open. [bgb_return](BGbReturn.lean#L88) starts at the input of [polar_select](../polarization/RHPolarSelection.lean#L46). It proves [BGbResult](BGbReturn.lean#L24) before recording membership. [bgb_model](BGbModel.lean) uses the existing closed example. The new modules import the [previous internal result](../bsd-grid-rate/BGeReturn.lean) and each other.

## The count is already fixed

Start with the same short equation, nonzero mask, retained prime $p$ and projective grid count $N_p$. Cover a list of distinct pairs by a box as in [BCeList](../bsd-cell-return/BCeMarks.lean). Use a prime wide enough for the existing [cell test](../bsd-cell-return/BCeCells.lean). Let $k$ be the length of the list, $\ell$ the number of marked hits, and $d$ the number of unmarked affine hits plus one for infinity.

[The two counts](BGbList.lean) come from splitting the very same grid. They give

$$
d+\ell=N_p,\qquad \ell\leq k,\qquad
\ell=k\ \Longleftrightarrow\ \text{every mark is a point}.
$$

Thus for **any list of actual points**, $d+k=N_p$. Adding a distinct point to the list removes exactly one hit from the unmarked cells. [bgb_collapse](BGbCollapse.lean#L22) removes the entire list from the complementary test below. It needs neither a free span nor a growth estimate.

The [existing two-point example](../bsd-long/selection/BRootReturn.lean#L22) on $y^2=x^3+8$ makes the distinction concrete. A point with $x=-7/4$ from this construction is free over the empty span. The root $(-2,0)$ is not. [broot_pair](../bsd-long/selection/BRootMark.lean#L37) gives equal remaining counts and unequal remaining index sums outside a fixed finite support. Here are the two outputs of the same scan, using $13/8$ for the first ordinate.

| $p$ | Mark removed | Remaining affine hits | Remaining index sum | $d+1$ |
|---:|---|---:|---:|---:|
| 5 | $(-2,0)$ | 4 | 60 | 6 |
| 5 | $(-7/4,13/8)$ | 4 | 56 | 6 |
| 82339 | $(-2,0)$ | 82730 | 280439368407033 | 82732 |
| 82339 | $(-7/4,13/8)$ | 82730 | 280438520871121 | 82732 |

The first prime is a small [finite example](readings.py). The second satisfies the width condition at radius 14. The [original scan](../bsd-tail/BARead.lean#L20) retains both outputs. Only the count enters the multiplier in [BGbAt](BGbBase.lean#L33). The example rules out recovering the freedom of each individual point from that count. It leaves the question of whether **some** free chain exists intact.

This distinguishes a choice of how to count from the [strict span requirement](../bsd-general/BUSpan.lean#L41). The latter belongs to the original definition of independence. The list contributes no independent numerical parameter once the point tests hold.

## A growth test without a list

Use the original $F_0=$ **BUCoeff**, the existing divisor pass $D$, $G=D^iF_0$ and $j=i+1$. On the same pass write

* $X(n)$ for the signed double total after keeping the powers of $p$, including 1, in $G$ and applying $D$,
* $Y(n)$ for the double total after keeping the complementary indices in $G$ and applying $D$,
* $T(n)=X(n)+Y(n)$ for the original double total of $DG$,
* $U(n)=n(n+1)/2$ for the double total of ones.

Put $q=(p-1)^i$ and $v=p^j$. All formulas here abbreviate existing relations on the rows. The [growth criterion](BGbCollapse.lean#L44) for fading at $j$ is exactly that at **every** retained prime, for all sufficiently large $n$,

$$
8\,|N_p q\,Y(n)+v\,U(n)|\ \leq\ U(n).
$$

The threshold may depend on the prime. This criterion has no choice of list, box, span, rate, or proposed rank. Eight is a sufficient precision constructed by three doublings. The proof makes no optimality or uniqueness claim for eight. The unchanged definition of fading still demands every precision for the full total.

The forward implication uses the [prime power calculation](../bsd-grid-rate/BGeSingle.lean). It gives $N_p q\,X(n)-v\,U(n)=o(n^2)$ unconditionally, in the sense of the existing signed boxes. Subtract this from $N_p q\,T(n)$. [bgb_observe](BGbRecover.lean) proves the displayed inequality under fading.

For the converse, [bgb_reverse](BGbReverse.lean#L24) allows even the marks and proposed count $k$ to vary with the prime. Suppose $\ell$ and $k$ are bounded independently of the prime. Suppose arbitrarily large retained primes pass the inequality with $b=d+k$ in place of $N_p$. Each successful prime must work at all sufficiently late endpoints.

1. [bgb_prime](BGbPrime.lean#L21) gives a fixed positive $s$ with $p\le sN_p$ outside a finite support. Hence $d$ grows beyond every bound since $\ell$ is bounded. [bgb_upper](BGbPower.lean#L36) gives $v\le s\,2^iN_p q$.
2. Write $bqT=(N_p qX-vU)+(bqY+vU)+(k-\ell)qX$. The first term has the previously proved rate bound and the second has the proposed bound. The third measures the entire discrepancy between the counts.
3. [bgb_estimate](BGbEstimate.lean#L24) bounds $b|T(n)|$ by $((\ell+k)(s\,2^i+1)+2)n^2$ eventually. For each requested precision choose a prime so large that $b$ absorbs this factor times the requested precision. Only then choose the endpoint threshold. [bgb_down](BGbDown.lean) gives the original full estimate.

Once fading follows, [bgb_local](BGbLocal.lean#L57) forces $k=\ell$ at **every** successful eligible observation. The two proposed multipliers would otherwise differ by at least $q$. The bound $N_p q\le3v$ and the two errors of size at most $U/8$ give the [contradiction](BGbLock.lean#L19). This uniqueness concerns eventual tests. A single endpoint may select a wrong count.

## Where the two questions meet

[BCeTrial](../bsd-cell-return/BCeTrial.lean) requires a strict span test for every proposed direction. It permits unverified ordinates. [bgb_joint](BGbJoint.lean#L41) fixes a length $k$, the equation and the pass. For every lower bound one may choose a new prime above it, box, span and trial list. Require that the list fits the box, the prime is retained and wide, and the [complementary test](BGbBase.lean#L33) passes with $d+k$. The resulting assertion is equivalent to

$$
\mathrm{BUIndependent}(k)\ \land\ \mathrm{BOFades}(F_0,j).
$$

In fact $\ell\le k$ suffices for the converse estimate. Then [bgb_fit](BGbJoint.lean#L21) restores all the points in any passing trial. In the other direction one actual chain supplies the trial, and fading gives its complementary estimate. Taking $k=j$ retains both tests at precisely the requested depth. Taking $k=0$ uses the empty chain. Existence of the trials passing the estimate has not been established from either property alone at $k=j$.

The original [denominator condition](../bsd-cell-return/BCeGate.lean#L24) gives an independent check with no proposed span. Mark all pairs in a fixed box satisfying that condition at two. The common tally $\ell$ is already supplied by [bce_common](../bsd-cell-return/BCeCommon.lean).

| Complementary observation at arbitrarily large eligible primes | Exact consequence in both directions |
| --- | --- |
| [Proposals can vary within a fixed interval](BGbRange.lean#L21) | Fading and $\ell$ lies in that interval |
| [One proposal fixed before choosing the prime](BGbRange.lean#L50) | Fading and the proposal equals $\ell$ |
| [A positive bounded interval succeeds in some box](BGbRank.lean#L33) | Fading and a first independent direction |
| [The proposal zero succeeds for each box](BGbRank.lean#L59) | Fading and absence of a first independent direction |

One direction already gives [arbitrarily many hits](../bsd-cell-return/BCeFirst.lean#L21) as the box grows. Their number alone does not count successive strict span enlargements.

## Which implications remain?

The [original reduction](../bsd-general/BUClaim.lean#L37) still requires initial thinness at depth zero. For a successor, one must derive the list-free bound from a strict span enlargement, and derive a strict enlargement from the bound. [biv_joint](../bsd-inversion/BIvJoint.lean) already fixes the normalized input row and its readings. [bsx_joint](../bsd-span-tests/BSxJoint.lean) retains a conjunction. [bge_joint](../bsd-grid-rate/BGeJoint.lean) has an implication that requires a complementary rate. These conclusions do not supply that rate from a chain. This development makes no assertion that the datum selects the internal question uniquely or that an external analytic identification has been proved.

### Restrictive conjunctions in the checked sources

The [dependency review](../verification/bsd-gate-balance/review.txt#L98) finds five first meetings of **BUAdvance** with **BOThin** through definition bodies and theorem types. Tracing their quantifiers gives the following distinctions.

| Statement | How growth enters |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L32) | Defines the desired conjunction with initial thinness. [bu_step](../bsd-general/BUClaim.lean#L37) proves equivalence with the original claim. |
| [bcn_marks](../bsd-center/BCnMark.lean#L34) | Supplies marks and a [fork](../bsd-slices/BSlFork.lean#L21). Its [active slice](../bsd-slices/BSlActive.lean#L21) transfers fading between readings and asks for successor fading in the last clause. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | Gives an equivalence with a sampled bound. Obtaining the bound itself is a separate step. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L22) | Gives a slice with a coefficient bound. The last implication starts by assuming successor fading. |
| [bsp_span](../bsd-spacing/BSpSame.lean#L91) | Gives arbitrarily long lists within the span. The second clause of [BSpMarked](../bsd-spacing/BSpSame.lean#L62) assumes fading at the stated positive depth. |

The [direct occurrences](../verification/bsd-gate-balance/review.txt#L271) of the universal and single-equation questions are reductions. A dependency search can focus the review. It cannot show an implication is impossible.

## Reproduction

Run from the compact-dual project root.

~~~sh
python3 -B bsd-gate-balance/check_gate_balance.py --build
python3 -B bsd-gate-balance/replay_checked.py
python3 -B bsd-gate-balance/check_gate_balance.py --inventory
python3 -B bsd-gate-balance/test_gate_balance.py -v
python3 -B bsd-gate-balance/review_gate_balance.py
python3 -B bsd-gate-balance/readings.py
~~~

The [checker](check_gate_balance.py) pins the previous kernel, checks direct suppliers and excludes rank dependencies from the list-free calculation. The [review](review_gate_balance.py) expands enclosing conjunctions, inspects theorem statements separately from proofs and follows the first meetings of growth with independence, advance and freedom. [Finite checks](readings.py) have no role in Lean. For $A=-1,B=1,p=5$, depth one, radius one, the true marked count is zero. At endpoint 30 only the incorrect count one passes. At endpoint 1000 only zero passes.

## Verification on this checkout

The [build](../verification/bsd-gate-balance/build.txt) and [second build](../verification/bsd-gate-balance/rebuild.txt) each completed all 25 modules and all 48 distinct axiom checks. The guard discarded and repeated BGbJoint in the first run and BGbSelect in the second. The final compiled objects agreed byte for byte across the runs.

The [empty-kernel replay](../verification/bsd-gate-balance/replay.txt) checked all 11,497 declarations and recorded 9,116 theorem statements. It matched the three input domains and rejected a corrupted proof. The general proof uses 8,245 declarations, including 6,675 theorems, without Nat or the concrete field model. The [source and proof inventory](../verification/bsd-gate-balance/summary.json) is pinned to the prior result. The [15 package tests](../verification/bsd-gate-balance/tests.txt) and [datum and thermal checks](../verification/bsd-gate-balance/audit.txt) passed. The [finite calculations](../verification/bsd-gate-balance/readings.txt) include 396,000 endpoint checks.
