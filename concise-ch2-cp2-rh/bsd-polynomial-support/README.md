# What the nonunit restrictions force on the same row

The general internal [BUBSD](../bsd-general/BUClaim.lean#L26) remains open. The joint restrictions do identify the same last weight. They also give a uniform bound on the signed total supported by all prime factors of the endpoint, even when their number grows. **The remaining quantity is the change in the middle scan.** [bzc_tests](BZcTests.lean#L30) proves that controlling this change at all precisions is equivalent to the original fading assertion.

Start at [BZcCore](BZcCore.lean#L31) for the conclusions independent of rank and [BZcJoint](BZcJoint.lean#L31) for what the list comparisons add. Both apply to every nonsingular short integral equation and every depth. All notation below abbreviates the existing relations. The source of the comparison is the [paper's common span](../../papers/bsd-compact-dual/tex/main.tex). No identification of external spans or growth laws is used as a premise.

## A single endpoint

Fix \(F=\mathrm{BUCoeff}(A,B,h)\) with its original nonzero mask and an actual row \(G=D^i F\) after \(i\) full divisor passes. Write \(T_G(n)=\sum_{a=1}^n(n+1-a)G(a)\). At \(n\ge2\), [bl_cut](../bsd-affine/BLCut.lean#L21) separates the unit, the spacings \(2,\dots,n-1\), and the final spacing. In this order their readings satisfy

\[
 T_G(n)+S_G(n)+W_G(n)=Z(n).
\]

Here \(Z\) is the double total of the indices. For a positive count \(t\), let \(G_t\) keep every index all of whose prime factors divide \(t\). This keeps arbitrary powers and intersections. Let \(H\) omit all indices sharing a prime with a fixed positive exclusion \(r\).

**Locality.** [bzc_local](BZcLocal.lean#L31) proves that retaining the readings at every divisor of \(n\) preserves the actual representative of \(W_G(n)\). At a spacing \(d\mid n\), both \(d\) and the complementary index divide \(n\), so induction applies to the earlier weight. If the spacing misses \(n\), the product is zero for any supplied earlier weight.

Take \(n\) avoiding \(r\), with every prime divisor of \(n\) also dividing \(t\). Then [bzc_compare](BZcMiddle.lean#L84) gives the same \(W_G(n)\) on \(G,G_t,H,H_t\). The index total is fixed. Cancelling the two matching terms proves

\[
 S_{G_t}(n)-S_G(n)=T_G(n)-T_{G_t}(n)
   =\sum_{\substack{a\le n\\ \exists p\mid a,\ p\nmid t}}(n+1-a)G(a),
\]

where \(p\) runs over primes. The same identity holds for \(H\). [bzc_identify](BZcChange.lean#L29) proves that any reading of the two middle scans gives this same complementary total.

## Simultaneous restrictions at two adjacent depths

For any precision \(m>0\) and exclusion \(r>0\), [bzc_moment](BZcMoment.lean#L44) gives a progression \(n\equiv1\bmod u\) on which **all** sufficiently late endpoints meet [BZcMoment](BZcMoment.lean#L31). The same \(n\) is a count, distinct from zero and one, and avoids the prime divisors of \(r\). Write \(W=W_G(n)\) and \(W'=W_{DG}(n)\). Then

\[
 m\le W,\quad m\le W',\quad mW\le n^2,\quad mW'\le n^2,\qquad
 W-W'=\sum_{\substack{d\mid n\\ d<n}} W_{DG}(d).
\]

This gap equals one at a prime and is at least \(m+1\) at a composite. The proof uses [bzb_nonunit](../bsd-moving-support/BZbNonunit.lean#L76) at both depths and [bzb_jump_low](../bsd-moving-support/BZbJumpLow.lean#L48). These restrictions therefore hold independently of whether the rank test succeeds.

## A uniform bound with no fixed number of primes

For each fixed degree \(k\ge1\), [bzc_uniform](BZcUniform.lean#L42) chooses one finite exclusion \(r\), which may include any prescribed finite set of primes. For each \(m\), it gives **one cutoff before \(n\) and \(t\)**. At every later positive \(n\), simultaneously for every \(1\le t\le n^k\),

\[
 m|T_{H_t}(n)|\le n^2,\qquad
 m|T_{G_t}(n)|\le n^2\quad\text{if }t\text{ avoids }r.
\]

The second bound in particular applies to \(t=n\) at the endpoints above. The earlier [moving support bound](../bsd-moving-support/README.md) fixed the number of new directions. Here the multiplier can have an increasing number of distinct primes. The degree and exclusion are fixed before the cutoff. There is no single bound in this proof for all degrees.

1. At a retained prime \(p\) the fourth-power bound [bza_quartic](../bsd-four-columns/BZaQuartic.lean#L33) is \(|F(p)|^4\le48p^3\). [bzc_primes](BZcPrime.lean#L96) obtains \((3|F(p)|)^8\le p^7\), \((3p)^8\le(p^2)^7\) and \(3^8\le p^7\) outside a finite set.
2. Use the signed **first** sum \(P(b)\) of the restricted row. The bound is \(|P(b)|^8\le c\,b^7\) for every positive \(b\). [bzc_stride](BZcDelay.lean#L79) reads a delayed first sum at its actual smaller quotient, including the empty prefix. The three contributions in [bzc_filter](BZcStep.lean#L36) use one common radius. Each restoration multiplies the cost by \(3^8\). [bzc_walk](BZcWalk.lean#L57) traverses the original omission and the \(i\) actual passes, fixing the total cost \(L\) before the prime.
3. Enlarge the exclusion through \(L^{k+1}\). In [bzc_collect](BZcCollect.lean#L67), a new prime raises \(c\) to \(Lc\), paid for by \(L^{k+1}\le p\). A repeated prime changes no support. Thus \(c^{k+1}\le t\) on the clean support. [bzc_rough](BZcRough.lean#L77) removes the excluded prime factors of an arbitrary \(t\) without increasing it.
4. For \(n\ge(m^8)^{k+1}\) and \(t\le n^k\), the inequalities imply \(m^8c\le n\). Every prefix through \(n\) therefore satisfies \(m|P(b)|\le n\). Adding the \(n\) bounds gives the original square estimate in [bzc_end](BZcEnd.lean#L54). The exponents and the factor three are proof choices. They add no condition to the datum or to the equation.

## What remains for the original coefficient

[BZcTest](BZcChange.lean#L46) asks for every positive precision \(m\), at each sufficiently late endpoint satisfying the two adjacent sets of restrictions, for one \(t\) with the following properties.

* \(1\le t\le n^k\), it avoids \(r\), and it contains every prime factor of \(n\).
* \(m|S_{G_t}(n)-S_G(n)|\le n^2\).

The forward direction in [bzc_test](BZcTest.lean#L31) takes \(t=n\). In reverse, even a different choice after seeing each endpoint suffices. Use precision \(2m\) to add the inside and complementary bounds. The first-sum estimate and [bcv_class](../bsd-collisions/BCvGaps.lean#L128) extend the result from one progression. [bzc_tests](BZcTests.lean#L30) proves the same equivalence on the omitted row \(H\) using [bsl_layer](../bsd-slices/BSlLayer.lean#L38). The endpoint restrictions on \(G\) stay fixed in both tests.

### If a late total fails

[bzc_failure](BZcFailure.lean#L75) applies if the full total on \(H\) fails at a late endpoint. The least positive multiplier \(t\) of a failing support on \(H\) must avoid \(r\) and satisfy \(t>n^k\). [bzc_loss](BZcFailure.lean#L38) transfers the failing support's deletion comparisons to \(G\). The sign is chosen once. Every prime in \(t\) is at most \(n\), occurs once in \(t\), and deleting it restores the bound. All the deleted contributions have that sign, including any intersections counted in several deletions. The theorem does not claim that \(t\) is least for the unrestricted \(G\).

For any split of the independent length, [bzc_joint](BZcJoint.lean#L46) keeps the two lists and their allowed replacements. The exclusion may depend on the replacement pair. One \(r\) then serves all the marked readings, both fading tests and the failure search for that pair.

For a prime \(p\mid t\) with \(n<p^2\), [bzc_edge](BZcEdge.lean#L43) uses the same surviving affine count \(c_p\) as the list test. Its loss is \((p-c_p)\) times the stride on the very same support. Consequently \(c_p\ne p\). If also \(p\le n<2p\), the stride is \(n+1-p>0\). A positive failure forces \(c_p<p\), and a negative failure forces \(p<c_p\), simultaneously for every such prime. The inequality \(t>n^k\) alone gives no prime in that interval.

### A finite check of the conjunction

On \(y^2=x^3-x+1\), take depth zero, \(n=55=5\cdot11\) and \(m=8\). The original mask is \(6\cdot23^2\). The two weights are \(63\) and \(48\). Both are at least eight, both pass the upper test against \(3025\), and their proper-divisor gap is \(15\ge9\). The [finite tests](test_polynomial_totals.py) compute the middle sums directly from the spacings.

| Reading at 55 | Signed total | Middle scan | Last weight | Sum of the three |
| --- | ---: | ---: | ---: | ---: |
| Original row | −468 | 29,665 | 63 | 29,260 |
| Only prime factors 5 and 11 | 8 | 29,189 | 63 | 29,260 |

Every \(1\le t\le55\) has \(|T_{G_t}(55)|\le211\), so all pass the square test. Only \(55\) in that range contains both prime factors of the endpoint. The middle change is \(-476\). Both \(8\cdot476\) and \(8\cdot468\) exceed \(3025\). The first failing support is \(1885=5\cdot13\cdot29\), with total \(-482\). At \(29\), the first multiple contributes \(-7\cdot27=-189\).

This example refutes a pointwise implication from the weight restrictions and inside bounds to the full bound. It uses a small endpoint and the original mask. It makes no claim about reaching the theorem's cutoff or disproving eventual fading.

## Review of the earlier conjunctions

The [prior scan](../verification/bsd-polynomial-support/prior-conjunctions.txt) and [current scan](../verification/bsd-polynomial-support/conjunctions.txt) keep distinct binders and alternative branches apart. The [additional review](../verification/bsd-polynomial-support/review.txt) groups direct comparisons with two, a strict lower bound of one, a positive predecessor, and positive nonunit counts. The groups can overlap. On the previous replay these signatures occurred in 16, 2, 117 and 61 declarations respectively. Nine of the 61 used the literal endpoint name \(n\). Including the new proofs there are 67 such declarations, 15 using \(n\). Across 6,359 BSD source declarations the scan finds 1,368 with two or more tracked conditions on the same \(n\). In 1,166 the conditions go beyond counting and positivity. These totals include both premises and conclusions. The [workspace index](../verification/bsd-polynomial-support/search.txt) checks additional Lean sources outside the replay. Searches using common spellings can miss equivalent formulations.

| Earlier conjunction | What the restriction actually controls |
| --- | --- |
| [BBGrowth](../bsd-block/BBGrowth.lean#L20) and [BBMiddle](../bsd-block/BBMiddle.lean#L19) | The first inequality simplifies to \(m\le W\). The second asks for a bound on \(Z-S=T+W\). |
| [bsr_match](../bsd-span-growth/BSrMatch.lean#L74) | \(k\ge2\) is a list parameter with \(t=k+1\). The second equivalence adds a complementary rate to the first measurement and adds fading to the conclusion. |
| [BSpTest](../bsd-spacing/BSpTest.lean#L22) | The nonunit \(j\) counts additional passes. The negative reading is downstream of fading at depth \(i+j\). |
| [BYnJoint](../bsd-common-sign/BYnJoint.lean#L25) and [brc_fixed](../bsd-prime-multiplicity/BRcFixed.lean#L22) | The positive predecessor is the parameter \(d\) of the prime bound, with \(s=d+1\). The chain supplies common marked readings and an equivalence with a further signed test. |
| [BYmMarks](../bsd-common-primes/BYmMarks.lean#L24) and [BUlCommon](../bsd-uniform-loss/BUlCommon.lean#L21) | The lower bounds of two refer respectively to a moving prime cutoff and a band of depths in the special axis case. |

All 25 direct references to BUBSD in the checked statements place it on one side of an equivalence. The literal same-depth search finds [BUClaim](../bsd-general/BUClaim.lean#L20) as the direct equality, which is its definition. These observations do not exclude a further proof by composition.

The proof [bzc_joint](BZcJoint.lean#L46) obtains the marks from independence. The two equivalences about fading already follow at every depth. In reverse, the proof recovers independence from the marks. It never derives the signed bound from those marks. By [BUStep](../bsd-general/BUClaim.lean#L32), the missing claims are initial fading and the equivalence of fading after the next pass with availability of an independent enlargement. Neither is assumed here.

## Verification

[bzc_direct](BZcDirect.lean#L20) and [bzc_return](BZcReturn.lean#L24) use the original [polar_select](../polarization/RHPolarSelection.lean#L46) input. Membership records a proved result. [bzc_model](BZcModel.lean#L21) gives the closed instance. The previous packages are unchanged. The audit checks use the inherited Lean kernel and foundational declarations.

[Guarded build](../verification/bsd-polynomial-support/build.txt) · [Kernel replay](../verification/bsd-polynomial-support/replay.txt) · [Axiom reports](../verification/bsd-polynomial-support/axioms.txt) · [Upstream checks](../verification/bsd-polynomial-support/upstream.txt) · [Inventory](../verification/bsd-polynomial-support/inventory.txt) · [Tests](../verification/bsd-polynomial-support/tests.txt).

The guard checked 3,324 compiled modules under the shared 9,536 MiB limit. The empty kernel replayed 13,895 declarations, checked 10,971 theorem statements, compared all three input domains with the locked datum and rejected a corrupted return proof. The general theorem uses 10,643 declarations and 8,530 theorems without the concrete model or Nat. The numbered build logs include a corrected elaboration error in the empty case of the outer scan. The final axiom reports cover all 43 new theorems and 17 definitions. All 17 package tests passed, including seven independent finite comparisons. The seven datum tests, 134 thermodynamics tests and 62 tests in the preceding support package also passed.

The proof graph of the local weight lemma, the uniform estimate, the simultaneous endpoint restrictions and the sign comparison contains neither rank nor fading tests. The total splitting and deletion proofs use the addition part of [bfs_totals](../bsd-finite-support/BFsSum.lean#L40). The second part of that earlier theorem mentions BOThin. No such premise enters these proofs.

Run from the compact-dual root. The replay checks the patched source, imports and object hashes before starting a new kernel driver.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-moving-support/test_moving_support.py -v
python3 -B bsd-polynomial-support/check_polynomial_support.py --build
python3 -B bsd-polynomial-support/replay_checked.py
python3 -B bsd-polynomial-support/check_polynomial_support.py --inventory
python3 -B bsd-polynomial-support/review_polynomial_support.py > verification/bsd-polynomial-support/review.txt
python3 -B bsd-polynomial-support/search_sources.py
python3 -B bsd-polynomial-support/test_polynomial_support.py -v
```
