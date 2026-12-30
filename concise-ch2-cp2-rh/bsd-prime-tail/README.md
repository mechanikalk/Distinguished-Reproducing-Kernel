# Which part of the signed total still needs a bound?

**The same large-prime terms now occur in both tests.** Lean proves how an independent family supplies the counts in those terms and how a bound on the remaining signed sum controls the full total. The general equivalence [BUBSD](../bsd-general/BUClaim.lean#L26) remains open.

## What the datum fixes

Start at [polar_select](../polarization/RHPolarSelection.lean#L46). The input domains are unchanged in [byl_direct](BYlDirect.lean#L51) and [byl_return](BYlReturn.lean#L30). The first proves the estimates from the recovered rows alone. The second applies them to the same $Q,e,o,K,L$ as [the preceding result](../bsd-strict-return/README.md), retaining the same origin and marking. Each theorem proves its conclusion before applying the membership rule.

Fix the short equation, its nonzero mask $h$, and the depth $i$. [bu_mask](../bsd-general/BUMask.lean#L25) already proves that any two masks for this equation agree. Write $G=D^i a$ for the [actual divisor passes](../bsd-order/BORepeat.lean#L20) from $a=\mathrm{BUCoeff}(A,B,h)$. [BUReading](../bsd-general/BUReading.lean#L20) gives a row at every depth. Agreement of the full double totals is equivalent to agreement of the depths. [bo_replace](../bsd-order/BOThin.lean#L50) makes the fading test invariant under changing representatives. At each retained prime the same reading gives
$$
N_p+G(p)=p+1+i.
$$
This identity holds at every depth, even before any independent direction has been supplied. In fact [bo_index](../bsd-order/BOIndex.lean#L26) reads off $i$ at the omitted prime two. This identifies which pass was taken. Deciding how many passes fade still needs the growth test.

The [fixed-pair test](../bsd-general/BUDetect.lean#L21) also matters here. It tests one rational pair at every retained probe in the specified family. Replacing that pair by separately chosen hits at each prime changes the quantifiers. The same issue arises for the span and its marks below.

The previous [inside test](../bsd-grid-split/BYjInside.lean#L24) permitted a cutoff chosen after the precision, with [a constraint](../bsd-grid-split/BYjCut.lean#L23) involving a row bound. For fixed precision and bound, prime sparsity eventually allows $r=n$. Then the test can include every spacing.

Here we choose a single partition for the estimate,
$$
r(n)=1+\lfloor\sqrt n\rfloor+4\pi(n).
$$
This formula is a proof choice. The datum supplies the counts and the square comparison. We do not claim it selects the number four uniquely. The successor of the root ensures $n\le r^2$. The factor four pays for the losses in [one step of the induction](BYlStep.lean#L47). [Existence](BYlCut.lean#L29) and [uniqueness up to row agreement](BYlCut.lean#L66) hold at each endpoint. [byl_range](BYlRange.lean#L26) proves that for each fixed $k$, eventually $k\le r(n)$ and $k r(n)\le n$. This uses [the earlier prime count estimate](../bsd-grid-split/BYjSparse.lean#L20). The partition uses no equation, depth, coefficient bound, marks or requested precision.

## The finite calculation

Write the existing double total and the same sum at spacing $d$ as
$$
T(n)=\sum_{a\le n}(n+1-a)G(a),\qquad
U_d(n)=\sum_{da\le n}(n+1-da)G(a).
$$
Indices start at one. Write $L_X=\sum_{r<p\le n} X(p)U_p(n)$ over primes, with $L_1$ using weight one. The [value](BYlPacket.lean#L27) is the unique row $V$ satisfying $V+L_1=T$. [byl_value](BYlValue.lean#L22) proves existence and uniqueness, ruling out a vacuous implication. On a successor $G=DH$, [byl_inside](BYlValue.lean#L38) identifies $V$ with the sum of the spacings of $H$ whose prime factors all lie at or below $r$, including spacing one.

The key estimate comes from [interpolation](../bsd-growth/BKInterpolate.lean#L20). For $n=pq+b$, $0\le b<p$,
$$
U_p(n)=(b+1)T(q)+(p-b-1)T(q-1).
$$
Both arguments on the right precede $n$. Suppose that for each earlier positive $d$ either $m|T(d)|\le k d^2$ or $m|T(d)|\le c$. Then [byl_price](BYlPrice.lean#L22) gives
$$
r m|U_p(n)|\le k n^2+r c n.
$$
[byl_outer](BYlOuter.lean#L24) and [byl_bound](BYlBound.lean#L23) add absolute values **after summing each signed column**. When $4c\pi(n)\le n$ this gives
$$
4m\sum_{r<p\le n}|U_p(n)|\le (k+1)n^2.
$$

At a single precision, [byl_limit](BYlLower.lean#L48) proves
$$
\big(4m|V(n)|\le n^2\ \text{eventually}\big)
\ \Longrightarrow\ \big(m|T(n)|\le n^2\ \text{eventually}\big).
$$
[byl_start](BYlStart.lean#L33) bounds the finite prefix and obtains a global quadratic bound by induction on the endpoint. [byl_lower](BYlLower.lean#L23) lowers an eventual coefficient $k+1$ to $k$ for $k\ge1$. A finite prefix supplies $c$, prime sparsity absorbs it, and the last comparison is $k+3\le4k$. Iterating gives coefficient one. No initial growth estimate on $T$ is an input. For all precisions the reverse follows from [bsm_absolute](../bsd-smooth/BSmAbsolute.lean#L22). This proves [byl_tail](BYlTail.lean#L28) for every admissible row, including depth zero.

## The restrictive conjunction

Let $S$ be the double total restricted to indices with no prime factor above $r$. Since $n\le r^2$, an index outside that part has exactly one prime above $r$, occurring once. Put $I(p)=p$ and $C(p)=p-G(p)$ at those primes. The [grid identity](BYlGrid.lean#L36) characterizes the same $V$ using only four scans,
$$
(V+L_1)+L_C=S+L_I .
$$
The underlying multiplication gives $T=S+L_G$ and $L_G+L_C=L_I$. Thus the signed quantity to estimate is exactly
$$
V=S+\sum_{r<p\le n}\big(p-1-C(p)\big)U_p(n).
$$
At retained primes $C(p)=N_p-1-i$. The minus one removes the point at infinity. The $i$ removes one affine cell for each insertion when a chain is supplied.

[byl_marks](BYlMarks.lean#L35) proves that independence at $i$ is equivalent to one span and one family of marks realizing those complementary counts for every sufficiently late endpoint and every prime in its range. The reverse tests each sufficiently large prime at $n=p$, where $2r(p)\le p$. The [grid path](../bsd-grids/BGdPath.lean#L21) still requires [freeness](../bsd-general/BUSpan.lean#L41) at each insertion. A list of distinct residue cells alone would lose that condition.

[byl_collect](BYlJoint.lean#L26) returns the exact same $L_C$ using the cells left by that fixed family. In [byl_joint](BYlJoint.lean#L67) both tests use one equation, mask, depth and actual coefficient row. The remaining comparison is between [BYlMarks](BYlMarks.lean#L23) and [BYlSmall](BYlJoint.lean#L46). One must still force the signed bound from those marks, and recover a free family from the bound. Already at depth zero the empty chain is available and one needs cancellation between $S$ and the columns weighted by $p-N_p$ at late endpoints.

Four earlier clauses matter when checking whether the missing result was proved elsewhere.

* In [BCrResult](../bsd-crossing/BCrReturn.lean#L24), the equivalence between independence and the bounded-start test is inside the right side of a biconditional with BUBSD. The separate clause proves the equivalence for fading.
* [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) identifies a joint witness with the conjunction of independence and fading. It gives neither implication from a single conjunct.
* [BYkDepth](../bsd-strict-return/BYkDepth.lean#L22) identifies the next depth from the first sum. Its double-sum clause requires both the depth match and fading. Replacing the double sum with the first changes the claim.
* [BMagResult](../bsd-magnitude/BMagReturn.lean#L23) gives a useful check on that distinction. At depth zero the absolute coefficient row passes the first-sum test and provably fails the double-sum test. This is a counterexample to promoting that bound in general. It is a different row from the signed coefficient in BUBSD.

At depth zero, six definitions in the audited BSD sources explicitly mention the original double-sum test on $a$ or fading at zero. The two outcome clauses in [BMagResult](../bsd-magnitude/BMagReturn.lean#L23) concern the absolute row or start with an implication from the desired bound. [BMvResult](../bsd-moving-prime/BMvReturn.lean#L22) gives an equivalence at zero. The other four contain the bound as a required conjunct in a comparison with the question itself.

| Required conjunct | Where the comparison is proved |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L32) | [bu_step](../bsd-general/BUClaim.lean#L37) gives the comparison per equation |
| [BKQuestion](../bsd-growth/BKGrowth.lean#L59) | [bk_universal](../bsd-growth/BKJoint.lean#L57) |
| [BMoTest](../bsd-moments/BMoBridge.lean#L23) | [bmo_bridge](../bsd-moments/BMoBridge.lean#L94) |
| [BRvTest](../bsd-recovery/BRvBridge.lean#L21) | [brv_bridge](../bsd-recovery/BRvBridge.lean#L75) |

The [review](../verification/bsd-prime-tail/review.txt) records the surrounding binders, direct kernel references, and expanded statements separately from proof dependencies. A search for clauses cannot exclude every possible composition of earlier proofs.

The shortest statement of what remains is still [bu_step](../bsd-general/BUClaim.lean#L37). Prove the original double-sum bound at depth zero. Then show that the next divisor pass fades exactly when some chain at the current depth admits a strict extension. Neither obligation requires an external comparison theorem.

## Finite checks and reproduction

[readings.py](readings.py) checks 25,000 exact splits on five equations at depths zero through four, 20,000 successor identities and 75,000 estimates. At $n=1000$, $r=704$ and 42 primes occur. For $y^2=x^3+8$ at depth zero, $S=20016$, $L_G=-27352$, $T=-7336$, $L_1=6228$, and $V=-13564$. The contribution removed can increase the absolute value at a particular endpoint.

Through 1000 the largest cofactor in a large-prime column is one. A separate check at $n=1000000$ exercises cofactors through three in 256,510 interpolations of the same curve's rows. It uses only the short prefixes needed by the columns. [These examples](../verification/bsd-prime-tail/readings.txt) give no asymptotic inference.

Run from the parent directory under the shared Lean guard. The driver verifies the compiler settings, [staging patch](../audit/direct-cycle.patch), source, import signatures and object hashes before kernel replay.

~~~sh
python3 -B bsd-prime-tail/check_prime_tail.py --build
python3 -B bsd-prime-tail/replay_checked.py
python3 -B bsd-prime-tail/check_prime_tail.py --inventory
python3 -B bsd-prime-tail/review_prime_tail.py
python3 -B bsd-prime-tail/test_prime_tail.py -v
python3 -B bsd-prime-tail/readings.py
~~~

The [incremental build](../verification/bsd-prime-tail/build.txt) covers 18 new files with 11 definitions and 27 theorems. All 38 declarations report no axioms. The guard discarded one object for BYlOuter and rebuilt it. A failed BYlGrid check was corrected and recompiled. [Earlier checks](../verification/bsd-prime-tail/audit.txt) include the datum and the predecessor package. The general proof uses the existing Lean logic and recursors. [byl_model](BYlModel.lean#L21) separately supplies the concrete instance.

The first kernel driver reported its checks before the resource guard stopped it on exit. The complete [rerun](../verification/bsd-prime-tail/replay.txt) verified 2,885 compiled modules. It compared the three input domains with the locked datum, replayed 12,896 declarations in an empty kernel, and rejected a deliberately corrupted proof. The general theorem uses 9,644 declarations including 7,772 theorems, without Nat or the concrete field model. The [source ledger](../verification/bsd-prime-tail/summary.json) covers 2,931 files including the inherited proof inputs.

All [20 tests](../verification/bsd-prime-tail/tests.txt) passed. They include mutations of the input, order of quantifiers, choice of row, column signs and strict endpoint condition. The [inventory check](../verification/bsd-prime-tail/inventory.txt) compares the saved kernel output, source fingerprints and inherited declarations. The [dependency report](../verification/bsd-prime-tail/review.txt) distinguishes the 3,606 declarations for the row estimate from the larger proof retaining earlier results. In particular the estimate uses neither BUIndependent nor BUFree. The grid path still uses BUFree.
