# What the signed total and the original grid determine

The [general internal BSD equality](../bsd-general/BUClaim.lean#L26) is still open. This proof removes a hypothesis on each proposed insertion. Start with a rational pair. The remaining grid count and three consecutive entries of one signed total detect whether that pair is a new point. The same measurement with one and two marks tests whether a position is outside a given span.

Read [the joint conclusion](BHqReturn.lean#L24) and [the original input](BHqReturn.lean#L74). [bhq_result](BHqReturn.lean#L54) derives the conclusion before the membership rule records it. [bhq_model](BHqModel.lean#L21) instantiates the same statement. The proof retains [BWsResult](../bsd-depth-signs/BWsReturn.lean). The locked datum, equation, mask, line rule, coefficient, divisor passes, signed totals and both sides of the target are unchanged.

## An exact test at a prime

Fix the equation and nonzero mask. Use $G=D^i F$ for any actual layer of its [coefficient](../bsd-general/BULocal.lean), $T$ for its [double total](../bsd-order/BOScan.lean) and $N_p$ for the original projective grid count. At a retained prime write

$$v=T(p)-2T(p-1)+T(p-2)=G(p), \qquad N_p+v=p+1+i.$$

These are the existing [second difference](../bsd-grids/BGdJump.lean) and [prime rule](../bsd-general/BUReading.lean). After marking cells let $R$ be the [remaining count](../bsd-removal/BVTally.lean), including the point at infinity. [BHqAt](BHqJump.lean#L21) tests $R+v=p+u$. Thus if the grid loses $\ell$ cells,

$$u=i+1-\ell.$$

[bhq_calibrate](BHqJump.lean#L27) proves the equivalence at that prime. [bhq_unique](BHqOffset.lean#L21) proves that two successful offsets agree as rows, even at an exceptional prime. The offset can be negative. It is measured from the same total and grid.

Take $s$ distinct signed points and propose **any fixed rational pair** $(x,y)$. The two signs at a single abscissa are different marks when the ordinates differ. [bhq_offset](BHqOffset.lean#L61) proves the following complete answer outside one finite exclusion.

| Proposed mark | Only possible $u$ | Reason |
|---|---|---|
| New signed point on the curve | $i-s$ | The grid loses $s+1$ cells. |
| Previously marked pair | $i-s+1$ | The marked cells are unchanged. |
| Pair off the curve | $i-s+1$ | No additional hit is removed. |

This also describes the effect of changing depth. At each fixed usable prime, increase $i$ by one and the observed $u$ increases by one, for either outcome. The normalized result $i+1-u$ is the number of deleted cells. Normalizing therefore cancels the contribution of that divisor pass. This explains why agreement of all such local tests is compatible with still needing a proof about growth.

The exclusion depends on the equation, old marks and proposed pair. It is chosen **before** the depth, representation of the divisor passes and proposed offset. The last case uses [bhq_point](BHqPoint.lean#L21). Clear the rational cubic error to a nonzero integer. At any prime larger than its magnitude a hit would force that error to vanish by [bgd_lift](../bsd-grids/BGdLift.lean#L65). For those primes the entire grid scan is unchanged for every old set of marks.

Here is the depth-one test on $y^2=x^3+8$ with no old marks. The values are from [the finite calculation](../verification/bsd-shallow/readings.txt).

| Prime | $v$ | $R$ for $(-7/4,13/8)$ | $R$ for $(3,4)$ | Offsets |
|---|---:|---:|---:|---|
| 11 | 1 | 11 | 12 | 1 and 2 |
| 19 | −7 | 27 | 27 | 1 and 1 |
| 367 | −3 | 371 | 372 | 1 and 2 |

The second pair has error $19$. One prime can therefore give a false match. The first pair and $(-2,0)$ give the same one-mark offsets at all three primes. Both are actual points. For independence the original line spans still matter.

## Where the conjunction acts

1. [bhq_single](BHqSingle.lean#L20) starts with no marks. The test with $u=i$ outside a finite set is equivalent to the rational pair being a point. There is no point hypothesis on the candidate.
2. [bhq_new](BHqSingle.lean#L45) tests an abscissa $x$ against a row-invariant family $C$. One fixed ordinate must pass the single-mark test. For every earlier rational pair $(a,b)$ with $a$ in $C$, test the implication on one and the same prime. If marking $(a,b)$ succeeds, marking both pairs must succeed at offset $i-1$. If $x$ were in $C$, the earlier pair could be the candidate itself. The repeated mark cannot pass that second test. Conversely, a live position outside $C$ passes every comparison. The exceptional primes may depend on the comparison pair.
3. [bhq_step](BHqStep.lean#L28) applies this to every challenger $y$ inside $C[x]$ that is new over $C$. There must be a new $z$ in $C[y]$ for which $y$ is still new over $C[z]$. This last reversal is essential. [bhq_chain](BHqStep.lean#L63) proves that the comparison recovers the original chain for **every** length $k$ and the same final family $C$, using one table throughout.
4. At two the mask forces $F(2)=0$. [bhq_depth](BHqRank.lean#L29) reads $i$ from $T(2)-2T(1)+T(0)$. [bhq_rank](BHqRank.lean#L48) uses that value for the offsets and for the chain length. At the first step [bhq_first](BHqFirst.lean#L21) requires only a fixed rational pair passing the one-mark test whose abscissa has a [pole at two](../bsd-poles/README.md).
5. Under fading, [bhq_support](BHqSupport.lean#L22) allows testing a fixed new pair on primes with negative contributions at every depth through $i$. After every finite exclusion one such prime must pass the same deletion test. The forward direction uses fading to supply the primes. The reverse direction uses the fixed pair and the exclusion in [bhq_test](BHqTest.lean#L22). The powers witnessing the signs can differ between layers.

## What the review establishes

[BIvJoint](../bsd-inversion/BIvJoint.lean) already fixes the normalized coefficient and the complete totals at a common depth. [bv_totals](../bsd-removal/BVCompare.lean) shows that fitted lists of equal size have identical totals. [ba_two](../bsd-tail/BAIdentify.lean) distinguishes individual signed points by an additional position sum. The present test uses the original grid counts and differences of the original total. It varies which cells are marked. No position sum or separately chosen numerical weight is needed.

[BHqRank](BHqRank.lean#L44) uses the original [line span](../bsd-general/BUSpan.lean). That span refers to points through closed families. The proof does not reconstruct the curve from a bare numerical sequence. The grid and the line rule belong to the given question. The independence test still quantifies over candidate positions and compares nested spans.

The [kernel dependency review](../verification/bsd-shallow/review.txt#L327) separates the definitions from the proof terms. BHqAt and BHqNew use the tally and second difference without BUPoint. BHqStep, BHqChain and BHqRank also use BUSpan, which reaches BUPoint. None of those definitions uses BUFree, BUIndependent, BOThin or BOFades. The [proof of the rank identification](../verification/bsd-shallow/review.txt#L403) has no growth dependency. The [ten direct appearances of BUBSD](../verification/bsd-shallow/review.txt#L208) in the checked theorem types are equivalences. The search for a proof also examined how the point, insertion and growth implications are used. The count of theorem names alone cannot exclude a new argument.

The same $T$ now appears in two exact readings. One asks whether the selected length admits the above successive comparisons. The other asks whether for every positive $m$, eventually $m|T(n)|\le n^2$ at **every** endpoint. Recovering the length and all candidate responses does not yet show that the two answers agree. In particular, the test of candidates works at every layer without any smallness assumption. Even at depth zero the empty chain alone gives no bound. At depth one the missing implication from fading must produce one fixed rational pair satisfying the pole and deletion tests. The converse needs the eventual bound from that witness.

## Verification

From the parent directory run the following commands. The Lean commands use the shared 9,536 MiB guard.

~~~sh
python3 -B bsd-shallow/check_shallow.py --build
python3 -B bsd-shallow/replay_checked.py
python3 -B bsd-shallow/check_shallow.py --inventory
python3 -B bsd-shallow/test_shallow.py -v
python3 -B bsd-shallow/readings.py
python3 -B bsd-shallow/review_shallow.py
~~~

The replay requires the pinned local sources and preparation patch, compiler, flags and checked build cache. The general argument inherits Lean types, logic, reduction and kernel checking. Only the closed model uses the concrete tower indexed by Lean natural numbers. The diagnostic calculations are independent of the Lean proof.

[The two incremental builds](../verification/bsd-shallow/build.txt) checked 11 files and emitted 26 axiom reports, all empty. [Fresh replay](../verification/bsd-shallow/replay.txt) checked 1,885 module signatures and object hashes, matched the three input domains to polar_select, replayed 10,955 declarations, checked 8,667 theorem statements and rejected a corrupted bhq_return. The general proof contains 6,226 theorems without Nat. The [datum and thermal checks](../verification/bsd-shallow/audit.txt) passed. The [package tests](../verification/bsd-shallow/tests.txt) exercise the constraints, inherited evidence and finite examples.
