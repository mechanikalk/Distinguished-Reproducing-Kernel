# What the same endpoint forces on the original row

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The new bound applies to the actual row after any number of divisor passes. There is no preliminary deletion of primes. It proves that every first crossing sufficiently far out needs more than any prescribed fixed number of distinct primes. The threshold depends on that number.

Read [BZeCore](BZeCore.lean#L32) for the estimates and [BZeJoint](BZeJoint.lean#L32) for the comparison with independence. [bze_direct](BZeDirect.lean#L20) and [bze_return](BZeReturn.lean#L24) use the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). The latter retains all previous conclusions. [bze_model](BZeModel.lean#L21) instantiates the theorem.

## Review of the nonunit restrictions

The [review](review_full_support.py) looks at the earlier signed-support proof and then the present proof. It tracks bound names on each branch separately, including shadowed names. It follows successors, order, equal rows, sums of counts, and divisibility of positive counts. It also recognizes the nonunit requirement in [BZcMoment](../bsd-polynomial-support/BZcMoment.lean#L31). The kernel dependency check uses theorem types and definition bodies to locate statements reaching both sides. The source pass indexes candidates, including premises. It cannot decide what is derivable.

Of 6,391 earlier BSD declarations, the extended rules flag 599 with a branch forcing a variable named \(n\) to be at least two. Of these, 410 have a branch fixing \(n=2\) and 190 have a branch with no such explicit equality. One belongs to both groups. Twenty-five read a total or signed crossing at that same \(n\). Only two of these also reach rank and a total or growth test through their definitions. The [report](../verification/bsd-full-support/review.txt) also checks other variable names and wider statements that can be used at nonunits.

* [BDrRead](../bsd-line-recovery/BDrRead.lean#L27) fixes \(n=2\). The reading identifies the depth. Once two presentations match, each test transfers to the other presentation. [BEnResult](../bsd-prefix-energy/BEnReturn.lean#L23) also uses the endpoint two under another name.
* [BZbJoint](../bsd-moving-support/BZbJoint.lean#L32) really does impose simultaneous equations at every \(n\ge2\). Write \(T\) for the double running sum, \(S\) for the middle scan and \(W\) for the last weight. A prime on a letter denotes the next pass. On this very endpoint, \(W=W'+q\) and \(T+S+q=T'+S'\). Thus \(T'-T=q+S-S'\). Even a sharp bound on \(q\) leaves the signed middle difference to estimate. The proof fixes all of these readings. There is no freedom to insert a different middle scan.
* [BBLayer](../bsd-block/BBLayer.lean#L33) places independence, [BBGrowth](../bsd-block/BBGrowth.lean#L20) and [BBMiddle](../bsd-block/BBMiddle.lean#L19) together. This is the closest apparent shortcut. With \(Z=T+S+W\) the index total, the nonunit clause of BBGrowth gives \(T+S+r\le Z\), hence \(r\le W\) on the indicated indices. [bb_middle](../bsd-block/BBMiddle.lean#L68) needs control of \(|Z-S|=|T+W|\). [BBNegligible](../bsd-block/BBMiddle.lean#L29) controls \(W\) on its own. [BCrSmall](../bsd-crossing/BCrSmall.lean#L20) controls only the first sum at square scale. The two direct statement uses of BBMiddle are equivalences with the desired smallness. Neither supplies that smallness from the other conjuncts.
* [BCeResult](../bsd-cell-return/BCeReturn.lean#L21) gives a cell tally at each prime. The positive tally for rank one uses the gate at two. [BCuControl](../bsd-cube/BCuControl.lean#L21) uses a fixed fourth position. [BWsResult](../bsd-depth-signs/BWsReturn.lean#L23) compares restricted prime sums under a selection premise. These are different readings of \(n\).
* [BZkResult](../bsd-finite-span/BZkReturn.lean#L23) includes a particularly close conjunction. At positive length the existence of a chain with its tail requirement is equivalent to independence **and** fading at the indicated successor depth. Proving existence of the chain without the tail only yields independence. [BSpTest](../bsd-spacing/BSpTest.lean#L22) obtains marked positions from independence and obtains fading from a separate smallness condition.
* [BXzExample](../bsd-scale/BXzRestrict.lean#L39) supplies a useful quantifier check. For every positive \(n\) there is a scaled presentation with independence at depth one and \(2T(n)=n^2+n\). The presentation is chosen after \(n\). A threshold uniform over those presentations is impossible. [BUClaim](../bsd-general/BUClaim.lean#L20) fixes the presentation first.

The [workspace search](../verification/bsd-full-support/search.txt) separately indexes 8,300 non-hidden Lean files. The direct uses of BUBSD in the earlier conclusions give equivalences. Neither the text search nor counting occurrences proves that there is no indirect argument.

## Restoring every prime

Fix the equation, its nonblank mask and a row \(G\) at depth \(i\). For \(t>0\) write \(G_t\) for the existing restriction to indices whose prime divisors divide \(t\). If \(p\mid t\), all powers of \(p\) are allowed. Write \(P_t\) for its first running sum and \(T_t\) for its second. The following formulas explain Lean's relations in ordinary notation.

1. [bze_primes](BZeCollectPrime.lean#L56) makes the earlier prime estimates persist when the exponent increases. This permits one exponent to handle the remaining primes too. [bze_collect](BZeCollect.lean#L31) pays once per distinct prime outside a finite exception.
2. [bze_start](BZeStart.lean#L30) uses the mask at the initial row. For an unmasked prime, [bze_trace](BZeTrace.lean#L46) combines the two signed recurrences. The new spacing is \(p^2\) and the coefficient is bounded by \(p^2-3\). [bze_filter](BZeFilter.lean#L24) uses this margin for \(j\ge p^6\). For masked primes the initial column vanishes, but divisor passes can restore nonzero entries.
3. [bze_diff](BZeDiff.lean#L33) applies the same difference twice so that the delayed term has spacing \(p^2\), including when \(p=2\). [bze_walk](BZeWalk.lean#L32) carries the bound through all passes. [bze_strip](BZeRestore.lean#L38) deletes all copies of the prime from the support. [bze_lift](BZeLift.lean#L58) restores the exceptional columns by prime induction. Each cost is fixed before choosing the support.

For a single \(j=s+1\), [bze_all](BZeAll.lean#L32) proves that for every degree \(d\) there is a count \(b\) such that every \(t>0\) admits a count \(c\) with
\[
 c^d\le b t,\qquad |P_t(n)|^j\le c n^{j-1}\quad(n>0).
\]
The exception parameter in [BZeCost](BZeRestore.lean#L65) is the unit in this conclusion. No prime divides the unit.

* Choose \(t=n\) and \(d=2\). The difference between the supported sums at \(n\) and \(n-1\) is exactly \(G(n)\). [bze_power](BZePower.lean#L64) gives a fixed \(C\) with \(|G(n)|^{2j}\le C n^{2j-1}\) at every positive index.
* Choose \(d=k+2\). For \(n\ge b\) and \(1\le t\le n^k\) we have \(bt\le n^{k+1}\). [bze_uniform](BZeUniform.lean#L36) gives, for every fixed \(k,m\), one threshold after which **every** such \(t\) satisfies \(m|T_t(n)|\le n^2\).

The second statement concerns all indicated supports on the original row. Taking \(t=n\) retains the entry \(G(n)\), but can discard other entries below \(n\). That substitution cannot identify \(T_n(n)\) with the full \(T(n)\).

## What a crossing would require

A [signed crossing](../bsd-signed-support/BZdCross.lean) begins with \(m|T(n)|>n^2\). Choose the sign of the full total and the least positive multiplier \(t\) for which \(T_{nt}(n)\) reaches or exceeds the full value in that direction. This is the existing order on support multipliers. The selection of this comparison is a proof choice. The row, its weights and the totals remain those of the datum.

[bze_large](BZeLarge.lean#L36) uses the uniform bound at degree \(k+2\). If \(t\le n^{k+1}\), then \(nt\le n^{k+2}\), contradicting the crossing once \(n\) is large. The earlier minimality proof makes \(t\) squarefree with every prime at most \(n\). [bze_fresh](BZeFresh.lean#L31) and [bze_many](BZeMany.lean#L40) show that for **every** \(0<r\le n\), simultaneously, the part \(a\) of \(t\) with exactly the primes outside \(r\) satisfies
\[
 t=a b,\qquad b\mid r,\qquad a>n^k,\qquad \#\{p:p\mid a\}>k
\]
where the count is over primes. The bound on \(a\) follows from \(b\le n\), and the count follows since \(k\) factors of size at most \(n\) have product at most \(n^k\).

[bze_joint](BZeJoint.lean#L49) fixes the progression parameter \(r\) and degree \(k\) before the split of the depth or any replacements. Independence gives two lists of the prescribed lengths. For each permitted replacement pair, a later product \(g\) includes the exceptions for its marked cells. For \(n\ge g\), [bze_marked](BZeMarked.lean#L43) applies the result with \(r=g\). Every surviving prime of the same crossing supplies the signed deletion and replacement comparisons, including the square contribution. The reverse rank test reads the cells at the prime itself. The marked exception product can depend on the replacement pair, as [BZbJoint](../bsd-moving-support/BZbJoint.lean#L32) requires.

[bze_test](BZeTest.lean#L37) proves that fading is equivalent to [BZeQuiet](BZeTest.lean#L31) on this same row. For each fixed precision, the latter eventually excludes these crossings at the simultaneous endpoints of BZcMoment. All the extra support restrictions in this test already hold at sufficiently late crossings, independently of rank. The threshold can grow with \(k\). We cannot choose \(k\) after seeing \(t\) and use the previous threshold.

**The missing step** is to prove that the independent lists prevent persistent crossings, and that the absence of persistent crossings supplies the required independent lists. In [BUStep](../bsd-general/BUClaim.lean#L32) the corresponding obligations are initial fading and the equivalence between fading after a divisor pass and an independent enlargement. The new individual bound and the supported total bound do not establish either obligation.

## Two exact checks on one row

[BInSeed](../bsd-intersections/BInSeed.lean#L20) gives a free direction on \(y^2=x^3+8\) at depth one. The [finite checks](test_full_totals.py) use the existing coefficient readings on the original first divisor row. They are independent of the Lean proof.

At precision \(m=13\), a prime and a composite endpoint both have the least multiplier \(266=2\cdot 7\cdot 19\). The totals are negative, so the crossing looks for the first supported value at or below the full total.

| \(n\) | \(W,W'\) | \(q\) | \(n^2\) | \(13\lvert T(n)\rvert\) | \(T(n)\) | Minimum \(T_{nt}(n)\) for \(1\le t<266\) | \(T_{266n}(n)\) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 97 | 82, 81 | 1 | 9,409 | 9,802 | −754 | −723 | −1,120 |
| 99 | 60, 36 | 24 | 9,801 | 9,971 | −767 | −722 | −952 |

Both satisfy the weight bounds and the respective prime and composite gap conditions. At 97 the next total is 8,833. The signed jump is 9,587 even though \(q=1\). The middle scans of 157,521 and 147,935 account for the other 9,586. If we delete the prime 2 from the crossing, the restricted total changes from −1,120 to −420. The signed contribution at all even indices is −700, including −124 from multiples of four. This occurs despite \(G(2)=1\). Prime 2 was masked on the initial row.

These examples rule out deducing the pointwise square bound just from independence and the simultaneous weights at a single endpoint. They say nothing against eventual fading for this fixed equation.

## Verification

The [empty-kernel replay](../verification/bsd-full-support/replay.txt) checks the original binder domains and rejects a deliberately corrupted proof. The [axiom reports](../verification/bsd-full-support/axioms.txt) cover all 49 new declarations. The [checks](check_full_support.py) compare the inherited proof graph to the pinned predecessor and check the proof dependencies and statement components. The estimated row, the support and the signed comparison are all internal. The test scripts play no role in constructing Lean witnesses.

The [guarded build](../verification/bsd-full-support/build.txt) covered 3,370 compiled modules. It reused the existing [direct cycle patch](../audit/direct-cycle.patch) in the temporary build directory. The earlier source packages are unchanged. Several incremental checks automatically discarded and retried objects after the guard stopped the worker. All retries passed. The independent replay checked 13,973 declarations including 11,024 theorems. The general proof uses 10,721 declarations and 8,583 theorems without Nat or the concrete model. The recorded source and kernel hashes are in the [inventory](../verification/bsd-full-support/summary.json).

All [16 new checks](../verification/bsd-full-support/tests.txt) passed, including five finite arithmetic checks. The [upstream checks](../verification/bsd-full-support/upstream.txt) include seven datum tests, 134 thermodynamics tests and 19 earlier signed-support tests.

Run from the compact-dual root.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-signed-support/test_signed_support.py -v
python3 -B bsd-full-support/check_full_support.py --build
python3 -B bsd-full-support/replay_checked.py
python3 -B bsd-full-support/check_full_support.py --inventory
python3 -B bsd-full-support/review_full_support.py > verification/bsd-full-support/review.txt
python3 -B bsd-full-support/search_sources.py
python3 -B bsd-full-support/test_full_support.py -v
```
