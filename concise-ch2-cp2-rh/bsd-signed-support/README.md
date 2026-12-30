# The signed total at the same nonunit endpoint

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The earlier conjunctions do determine a common last weight. The new proof pins the remaining change of the middle scan to the sign and size of the actual full total. In particular the same number separates the cost of deleting a prime from the gains of all its smaller replacements.

Start with [BZdCore](BZdCore.lean#L31) for statements independent of rank. See [BZdJoint](BZdJoint.lean#L31) for the conclusions with independent lists and their allowed replacements. Both concern the original coefficient of an arbitrary nonsingular short integral equation at every depth. The proof uses the original relational input and the recovered order, divisor scans, prime directions and affine cells. The choice to order possible support multipliers is a proof device.

## Review of the earlier conjunctions

The [source review](review_signed_support.py) keeps the same bound variable within a branch. It separates alternative branches, equivalences and shadowed variables, then propagates lower bounds through successor, order, and primality. It also follows the elaborated statements and definition bodies to their rank and growth predicates. A mention in another conjunct may concern a different reading. A condition in a premise may require a proof of its own.

On the [previous inventory](../verification/bsd-signed-support/prior-conjunctions.txt), 559 of 6,359 BSD declarations have a branch with a variable named \(n\) reaching at least two under these rules. In 410 declarations a branch fixes \(n=2\). Another 150 have a branch without that explicit equality, with one declaration in both groups. Sixteen have a direct total at the same \(n\) on such a branch. Two of those sixteen also reach rank and growth or total predicates through their definitions.

* [BDrRead](../bsd-line-recovery/BDrRead.lean#L27) reads the depth at **two**. Matching depths transfers the independence statements between presentations and separately transfers their fading statements. [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) makes the same distinction for the prime equations.
* [BZbJoint](../bsd-moving-support/BZbJoint.lean#L32) really does hold for **every nonunit**. [bzb_jump](../bsd-moving-support/BZbJump.lean#L40) compares \(T+S\) at adjacent depths. The last weights differ by exactly the proper divisor sum. The remaining terms \(S\) and \(S'\) have no separate bound from this equation. [bzb_nonunit](../bsd-moving-support/BZbNonunit.lean#L76) supplies the weight bounds and a first-sum estimate at all depths, including depths with no supplied chain.

Allowing **any variable name** in the direct total comparison adds [BEnResult](../bsd-prefix-energy/BEnReturn.lean#L23). Its \(q\) equals two and \(T_G(2)=2+i\). [BEnAtDepth](../bsd-prefix-energy/BEnLayer.lean#L24) would give two successive fading statements from [BEnSmall](../bsd-prefix-energy/BEnSmall.lean#L22). The direct uses of that predicate require it as an input. The same search also finds the prime branch of BZbJoint where the surviving cell count equals the last weight.

Three other joint declarations have a lower bound on an \(n\) outside the branches explicitly fixing it to two. [BCeResult](../bsd-cell-return/BCeReturn.lean#L21) uses a prime parameter for the cell count, [BCuControl](../bsd-cube/BCuControl.lean#L21) sets the number of corners to four, and [BWsResult](../bsd-depth-signs/BWsReturn.lean#L23) compares charges on selected negative terms. The further estimate there assumes fading.

In [bgb_rank](../bsd-gate-balance/BGbRank.lean#L33) and [bgb_zero](../bsd-gate-balance/BGbRank.lean#L59), the positive and zero cases both have fading as a conjunct. [BGbCheck](../bsd-gate-balance/BGbBase.lean#L25) itself requires an eventual signed bound. In [bex_checks](../bsd-excursion/BExChecks.lean#L40), [BCnSample](../bsd-center/BCnSample.lean#L37) supplies an equivalence and [BExJoint](../bsd-excursion/BExJoint.lean#L23) takes later fading as a premise. Across the [current statements](../verification/bsd-signed-support/conjunctions.txt), 566 of 6,391 BSD declarations reach the lower bound on a variable named \(n\). The 25 direct type references to BUBSD all put it on one side of an equivalence. The review found no supplier for the full equivalence. The search is an index of common forms and cannot establish unprovability.

## Fixing the comparison to the full value

Fix the actual row \(G=D^iF\), where \(F=\mathrm{BUCoeff}(A,B,h)\). Write \(H=G\) for the direct argument. It also applies to the row \(H\) obtained by removing multiples of primes dividing one positive count \(r\). The notation \(H_v\) keeps indices all of whose prime factors divide \(v\), with all powers retained. Write \(T\) for the signed double running total, \(S\) for the middle scan, and \(W\) for the last weight.

At \(n\ge2\), suppose \(m|T_H(n)|>n^2\). Choose \(j\) equal to \(m\) or \(-m\) so that \(d=jT_H(n)>n^2\). [bzd_first](BZdFirst.lean#L73) finds the least positive \(t\) satisfying
\[
 jT_{H_{nt}}(n)\ \ge\ d .
\]

The recovered counts supply a common multiple through \(n\), so the search terminates. It includes equality. Holding the factors of \(n\) fixed gives every tested row exactly \(W_H(n)\) by [bzc_local](../bsd-polynomial-support/BZcLocal.lean#L31). Hence for every positive \(s\)
\[
 S_{H_{ns}}(n)-S_H(n)=T_H(n)-T_{H_{ns}}(n).
\]
[bzd_middle](BZdMiddle.lean#L63) proves the directed difference is strictly positive when \(s<t\) and nonpositive at \(t\). [bzd_cross](BZdCross.lean#L36) proves both directions of this description of a failed square test, including the prime comparisons below.

### Removing or replacing a direction

For every \(p\mid t\) write \(t=pa\), \(v=na\). [bzd_needed](BZdFactors.lean#L30) forces \(p\le n\) and \(p\nmid v\). In particular no prime occurs twice in \(t\). Let
\[
 E=T_H(n)-T_{H_v}(n),\qquad L_b=T_{H_{bv}}(n)-T_{H_v}(n).
\]
For every prime \(q<p\) missing from \(v\), [bzd_loss](BZdLoss.lean#L44) proves
\[
 0<jE\le jL_p,\qquad jL_q<jE.
\]
Indeed \(qa<t\). [bzd_exchange](BZdExchange.lean#L30) identifies each gain with exactly the multiples of its prime, including their intersections with the old directions. All the alternatives share one \(E\).

### Repeated prime factors

For either prime, now called \(p\), let \(v\) be the common base missing \(p\). On the original row the exact identity in [bzd_square](BZdSquare.lean#L39) is
\[
 L_p=G(p)\sum_{pb\le n}(n+1-pb)G_v(b)
       +\sum_{\substack{d\le n\\p^2\mid d}}(n+1-d)G_{pv}(d).
\]
[bzd_once](BZdOnce.lean#L30) uses the prime cube where \(p\) occurs exactly once. Its cofactor lies in the old base \(v\). The second sum includes all higher powers and vanishes for \(n<p^2\). If \(p\le n<2p\), the first stride is \(n+1-p\).

For one pair of replacement lists belonging to an independent selection, [bzd_pair](BZdPair.lean#L46) substitutes \(p-c_p\) for \(G(p)\), where \(c_p\) is the surviving affine count. It does this simultaneously for the selected prime and the clean alternatives. At a clean endpoint, [bzd_clean](BZdFactors.lean#L61) ensures the chosen multiplier avoids \(r\) too, so these are the actual losses on \(G\). In this comparison \(E\) still uses the full row **after** the fixed omission.

The order of quantifiers matters. One exclusion works for every endpoint and prime after fixing the replacement pair. [bzb_no_common](../bsd-moving-support/BZbSame.lean#L31) proves that a single exclusion for all replacements of a nonempty second list is impossible for the earlier mark test.

## The remaining growth problem

For each fixed \(k\), [bzd_large](BZdLarge.lean#L37) uses [bzc_uniform](../bsd-polynomial-support/BZcUniform.lean#L42) at degree \(k+1\). For one fixed omission, each precision and every sufficiently late failure on \(H\), the multiplier must satisfy \(t>n^k\). Otherwise \(nt\le n^{k+1}\), contradicting the bound on that restricted total. [bzd_length](BZdLength.lean#L55) then forces more than \(k\) distinct new primes. This conclusion uses \(p\le n\) and the exclusion of repeated primes. The omission can depend on \(k\).

[bzd_test](BZdTest.lean#L38) proves that fading of the original coefficient at depth \(i\) is equivalent to the eventual absence of these large crossings on the omitted row at [BZcMoment](../bsd-polynomial-support/BZcMoment.lean#L31) endpoints. The same two adjacent weights, square bounds and exact proper-divisor gap are required together. [bzc_moment](../bsd-polynomial-support/BZcMoment.lean#L44) supplies those endpoints on a progression. The first-sum estimate extends the bound to all sufficiently late endpoints.

[bzd_joint](BZdJoint.lean#L45) obtains the marked comparisons from independence. Its reverse direction uses the loss at the prime itself to recover the rank test. The equivalence about fading follows separately at every depth. Neither direction proves that independence excludes all sufficiently late crossings, or that their absence supplies independent picks. In [BUStep](../bsd-general/BUClaim.lean#L32) the missing assertions remain initial fading and the equivalence between fading after a further divisor pass and a strict independent enlargement.

## Finite checks of the proposed implications

The [eight independent checks](test_signed_totals.py) use the existing [finite readings](../bsd-general/readings.py). They compute both running totals and then the middle sum directly from the spacings. They test every smaller multiplier, with repeated prime factors allowed. None supplies data to Lean.

**Why keep the actual sign?** At depth zero on \(y^2=x^3-x+1\), take \(n=17\) and \(m=9\). The full total is \(-60\), the last weights are \(13,12\) and the gap is one. The earlier absolute search with base 17 fails first at \(t=11\) with **+35**. The first negative failure is \(-49\) at \(35\). The first to reach the full oriented value is \(-74\) at \(455=5\cdot7\cdot13\). Dropping 13 leaves \(-49\). To reach \(-60\) the deficit is \(-11\). The 13 column gives \(-25\), while 11 would give \(+14\).

**A zero prime entry can still be essential.** At depth zero on \(y^2=x^3-2\), take \(n=31\), \(m=6\). The empty chain exists. The original row gives \(-161\), and \(966>961\). Its weights \(27,26\) meet both bounds and the prime gap. The largest absolute total over **all** ordinary supports \(1\le v\le31^2\) is \(155\), so \(6\cdot155\le961\). Yet the first multiplier attaining the full sign and size is \(1235=5\cdot13\cdot19\), with total \(-186\). Removing 5 gives \(-151\). Here \(G(5)=0\) and \(G(25)=-5\), so the entire loss is \(7(-5)=-35\). This refutes dropping the square term outside the range \(n<p^2\).

**At a verified free position.** [BYjStart](../bsd-grid-split/BYjStart.lean#L23) gives a free abscissa \(-7/4\) and a dependent abscissa \(-2\) on \(y^2=x^3+8\). [BInSeed](../bsd-intersections/BInSeed.lean#L20) supplies independence at depth one. On the original first divisor row at \(n=83\), \(m=17\), the two weights are \(82,81\) and the gap is one. The square is \(6889\). The full total gives \(17\cdot425=7225\). Here are the readings with **no additional omission**.

| Multiplier | Signed total | Middle scan |
| --- | ---: | ---: |
| 1 | 84 | 98,604 |
| 2 | 462 | 98,226 |
| 19 | −371 | 99,059 |
| 95 | −528 | 99,216 |
| Full row | −425 | 99,113 |

The first absolute failure at 2 has the opposite sign. The first support reaching the actual signed value occurs at \(95=5\cdot19\). The change needed from 19 is \(-54\). The 5 column contributes \(79-4\cdot59=-157\). Thus the positive prime coefficient \(G(5)=1\) supplies a strictly negative column on a curve with a verified free direction.

For a separate finite check use \(i=1\), \(m=7\) and omit the prime factors of the mask and of \(11\cdot17\). At both endpoints the first multiplier is \(1729=7\cdot13\cdot19\).

| \(n\) | Last weights | Original \(T_G\) | Omitted \(T_H\) | Largest absolute \(T_{H_v}\) for \(v\le n^2\) | \(T_{H_{1729 n}}\) | Replacement gain from 5 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 29 | 28, 27 | 80 | −121 | 117 | −133 | +5 |
| 31 | 34, 33 | 71 | −146 | 136 | −157 | −1 |

At \(31\), \(7\cdot136=952\le961<1022=7\cdot146\). The gain from inserting 5 after deleting any of the three primes is \(27-28=-1\). The sign reverses if only the prime itself is retained. At \(5,7,13,19\) either mark leaves the same count and a different sum of cell positions. This is the distinction made by [BClPair](../bsd-cancellation/BClPair.lean#L38).

These are pointwise tests. The finite exclusions were chosen for the examples. No claim is made that they are the ones produced by the uniform theorem or that the endpoints exceed its cutoffs. Fixed omission preserves eventual fading. It need not preserve the sign or size at a particular endpoint.

## Verification

[bzd_direct](BZdDirect.lean#L20) and [bzd_return](BZdReturn.lean#L24) use the [polar_select](../polarization/RHPolarSelection.lean#L46) binders. [bzd_model](BZdModel.lean#L21) instantiates the same theorem using the original closed model. The input, the preceding Lean packages and the definition of the goal are unchanged. The arguments inherit the host logic and kernel of the locked proof.

[Guarded build](../verification/bsd-signed-support/build.txt) · [Axiom reports](../verification/bsd-signed-support/axioms.txt) · [Empty-kernel replay](../verification/bsd-signed-support/replay.txt) · [Inventory](../verification/bsd-signed-support/inventory.txt) · [Tests](../verification/bsd-signed-support/tests.txt) · [Upstream checks](../verification/bsd-signed-support/upstream.txt) · [Review](../verification/bsd-signed-support/review.txt) · [Workspace search](../verification/bsd-signed-support/search.txt).

The shared guard checked 3,342 compiled modules under the 9,536 MiB cap. The driver replayed 13,927 declarations and checked 10,991 complete theorem statements. The general proof uses 10,675 declarations and 8,550 theorems without Nat or the field model. It rejected a corrupted return proof and verified all three binder domains. The final axiom reports cover 23 new theorems and 12 definitions. All 19 tests passed, including the eight finite checks. The upstream checks passed all seven datum tests, 134 thermodynamics tests and 17 tests of the preceding package. The intermediate logs preserve a corrected local name error and the guard's automatic retries after object writes.

The sign search, the support bound, the length argument and the single-power calculation are independent of rank and fading in the proof graph. Splitting totals uses the additive component of [bfs_totals](../bsd-finite-support/BFsSum.lean#L40), whose other component mentions BOThin. No fading premise enters the splitting argument.

Run from the compact-dual root.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-polynomial-support/test_polynomial_support.py -v
python3 -B bsd-signed-support/check_signed_support.py --build
python3 -B bsd-signed-support/replay_checked.py
python3 -B bsd-signed-support/check_signed_support.py --inventory
python3 -B bsd-signed-support/review_signed_support.py > verification/bsd-signed-support/review.txt
python3 -B bsd-signed-support/search_sources.py
python3 -B bsd-signed-support/test_signed_support.py -v
```
