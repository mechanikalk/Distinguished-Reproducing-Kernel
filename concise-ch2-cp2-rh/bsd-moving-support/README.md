# What the joint restrictions at \(n\ge2\) force

**The general internal [BUBSD](../bsd-general/BUClaim.lean#L26) is open.** The earlier growth implication from a positive independent depth can now be proved at **every** depth without that premise. [bzb_nonunit](BZbNonunit.lean#L76) proves the lower and upper weight restrictions and the first-sum bound together. [bzb_jump](BZbJump.lean#L40) identifies exactly which sum changes at every nonunit. [bzb_window](BZbWindow.lean#L57) locates the remaining signed estimate where the restrictions hold simultaneously.

Start at [BZbJoint](BZbJoint.lean#L32) to see the quantifiers together. Fix \(A,B\), their nonzero mask \(h\), a depth \(i\) and an actual row \(G_i\) reached by \(i\) divisor passes on \(F=\mathrm{BUCoeff}(A,B,h)\). All formulas below refer to those readings. The symbols for ordinary arithmetic summarize Lean's row relations.

## Which two quantities were being compared?

For \(n\ge2\), write \(T_i(n)=\sum_{a=1}^n(n+1-a)G_i(a)\). Write \(W_i\) for the [last weight](../bsd-affine/BLWeight.lean), \(S_i\) for the middle scan over spacings \(2,\ldots,n-1\), and \(Z\) for the double total of the indices. [bl_cut](../bsd-affine/BLCut.lean#L21) gives the exact decomposition

\[
T_i(n)+S_i(n)+W_i(n)=Z(n).
\]

| Restriction on this row | What it says |
| --- | --- |
| [BBGrowth](../bsd-block/BBGrowth.lean#L20) | For any \(r>0\), outside a finite set of prime factors, a further allowed prime step multiplies the weight by at least \(r\). At \(n\ge2\) the inequality \(T_i+S_i+r\le Z\) reduces to \(r\le W_i\). |
| [BBNegligible](../bsd-block/BBMiddle.lean#L29) | For each fixed \(k>0\), eventually \(k\lvert W_i(n)\rvert\le n^2\) at every endpoint. |
| [BBMiddle](../bsd-block/BBMiddle.lean#L19) | For each fixed \(k>0\), eventually \(k\lvert Z(n)-S_i(n)\rvert\le n^2\). The expression inside is \(T_i+W_i\). This is equivalent to fading. |

In [BBLayer](../bsd-block/BBLayer.lean#L33) the independent length can be different from the depth of the row. Following the actual premise back through the proof reveals that it was used to leave a margin in a prime grid. The collision estimates [bcv_saving](../bsd-collisions/BCvFirst.lean#L38) and [bcv_room](../bsd-collisions/BCvRoom.lean#L22) already leave that margin. [bzb_rate](BZbNonunit.lean#L30) feeds it into the existing power-column rules at the required depth. [bzb_growth](BZbNonunit.lean#L52) then uses the old lower step and the exact cut. No point, independence or fading assumption enters that proof.

The restricted test [BZbWindow](BZbWindow.lean#L30) is equivalent to fading even if tested **only** on late \(n\ge2\) satisfying all of

* no prime factor of \(n\) divides any fixed positive exclusion \(r\),
* \(k\le W_i(n)\),
* \(k W_i(n)\le n^2\).

For the reverse implication take precision \(2k\). Let \(g\) be the exception supplied by growth at that precision. Every sufficiently late \(n\equiv1\bmod rg\) meets all three restrictions. Subtract the last weight from \(Z-S_i\) on that progression. The previously proved first-sum estimate and [bcv_class](../bsd-collisions/BCvGaps.lean#L128) fill its bounded gaps. This argument proves that the restricted set of endpoints suffices. It still requires the signed bound on those endpoints.

## What one extra pass changes

At every \(n\ge2\) the two layers use the same endpoint, index total and predecessor. Put \(U_i=T_i+S_i\). Lean proves

\[
 U_{i+1}(n)-U_i(n)=W_i(n)-W_{i+1}(n)
   =\sum_{\substack{d\mid n\\d<n}} W_{i+1}(d).
\]

For any fixed \(r\ge0\), [bzb_jump_low](BZbJumpLow.lean#L48) gives a single finite prime exclusion. On indices avoiding it the increment is one at primes and at least \(1+r\) at composites. This applies to repeated prime factors as well. It controls a combined reading. Subtracting the middle-sum change is necessary to recover the change in \(T_i\).

For instance on \(y^2=x^3-x+1\) at \(n=35\), the proper divisors give \(1+6+10=17\).

| Depth | Full total \(T\) | Middle \(S\) | Last \(W\) | \(T+S\) | Total restricted to 5 and 7 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | −233 | 7926 | 77 | 7693 | −146 |
| 1 | 8 | 7702 | 60 | 7710 | −102 |
| Change | 241 | −224 | −17 | 17 | 44 |

At \(n=67\), depth zero and \(k=10\), \(W=53\) satisfies both weight inequalities and \(T+S+10\le Z\). Yet \(10\lvert Z-S\rvert=4810>4489\). This finite check distinguishes the pointwise inequalities. It says nothing about whether a later cutoff works.

## Which choices are actually shared?

The [paper's finite span comparison](../../papers/bsd-compact-dual/tex/main.tex) motivates identifying the two readings on the same input. No external span or growth law is assumed here.

* [bzb_cells](BZbCells.lean#L30) proves both directions of the identification. At a retained prime, the existing marked comparison succeeds exactly when the surviving affine count \(c\) satisfies \(c+G_i(p)=p\). [bzb_same](BZbSame.lean#L46) identifies this very \(c\) with \(W_i(p)\) and puts it into the middle-scan identity.
* [bzb_together](BZbTogether.lean#L43) applies the condition to every permitted pair of replacements in a split of the depth. For each such pair a single finite exclusion serves every fresh prime and every subsequent failure search. The list and span requirements of [BYySub](../bsd-cross-difference/BYyPick.lean#L22) remain in force.
* [bzb_pole](BZbPole.lean#L82) uses an actual free replacement whose last point has a pole at every prime dividing a prescribed positive count. Those primes must all belong to any valid exclusion for that replacement. Thus [bzb_no_common](BZbSame.lean#L31) rules out choosing one finite exclusion **before** all replacements of a nonempty second list, even with the first list fixed. For each fixed replacement the exclusion may still be used as \(r\) in the restricted test.
* The earlier [bza_locked](../bsd-four-columns/BZaEdge.lean#L105) is an equivalence with **both** independence and fading. The rank proof supplies the hit. Its proof does not supply the late square estimate for the marked total.

## Other conjunctions on the same candidate

The [current review](../verification/bsd-moving-support/conjunctions.txt) and [proof references](../verification/bsd-moving-support/review.txt) distinguish a restriction on a named argument from a conclusion about it. In particular, the only direct equivalence found by the literal same-coefficient, same-depth search is the definition of [BUClaim](../bsd-general/BUClaim.lean#L20). All 25 direct references to BUBSD in the replayed statements put it on one side of an equivalence. The four direct references to BUStep pair it with BUClaim or BUBSD. This leaves the possibility of assembling a proof from other statements. Here are the closest indirect routes.

| Earlier theorem | What must still be supplied |
| --- | --- |
| [bin_weights](../bsd-intersections/BInWeights.lean) | Uniqueness of an increment at a nonunit and the fresh-prime factor hold for a stack of proper-divisor passes. The premise is the stack. Its length does not count independent points by that theorem. |
| [bsr_match](../bsd-span-growth/BSrMatch.lean#L74) | The second equivalence adds a rate on the complementary positions to the same measurement used in the first. Its right side adds fading. The first equivalence supplies only the supported rate. |
| [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) | This relates advancement to two exact grid scans on one actual row. The final scans require paths for the old family and the enlargement. Their equalities contain no late square bound for the whole next row. |
| [byc_alternative](../bsd-layer-growth/BYcAlternative.lean#L23) | One branch compares the signed and absolute totals at some endpoint above a threshold. The other gives a square-bound violation. These are alternatives. Even the first branch uses a different denominator and quantifier from fading. |

## Moving prime supports

Keep the terms of \(G_i\) whose prime factors all divide \(ra\), including the unit and arbitrary powers. This restriction is applied **after** the divisor passes. [bzb_uniform](BZbUniform.lean#L53) proves one cutoff for all multipliers \(a\) formed by at most \(g\) prime steps, counting repetitions, with fixed positive \(r\). The choices can depend on the endpoint. The induction handles small primes together by increasing the base and uses [bza_save](../bsd-four-columns/BZaSave.lean#L30) to restore large prime columns through every pass. [bzb_outside](BZbOutside.lean#L47) shows fading is equivalent to a bound on the complementary terms, whether one tests every such support or chooses just one per late endpoint.

If the full total fails at a sufficiently late endpoint, [bzb_failure](BZbFailure.lean#L41) finds the **least positive multiplier** whose restricted total fails. [bzb_unique](BZbSame.lean#L69) gives uniqueness up to row agreement. It has more than \(g\) distinct new prime factors. [BZbLoss](BZbLoss.lean#L32) fixes the sign before considering any deletion. Removing any one of the new primes restores the bound. Each removed total has the sign of the failing restricted total. A term divisible by two of the primes occurs in both losses. For \(n<p^2\) the loss at \(p\) is exactly \(G_i(p)\) times the stride of the same restricted row. The multiplier and that stride can both be negative.

The cutoff depends on \(g\). A single cutoff covering arbitrarily many new factors would require an additional argument. This argument describes what any late failure would entail. Its existence is left open.

## Review and verification

The [prior review](../verification/bsd-moving-support/prior-conjunctions.txt) traced 394 earlier declarations reaching a rank and growth predicate and 540 reaching a rank predicate and a total. The scoped scan found 1,324 declarations with at least two tracked conditions on the same binder named \(n\). In 1,124 of them the conditions went beyond being a count and being positive. These counts include hypotheses as well as conclusions. The scan keeps alternative branches and distinct binders apart. It is a source index, so differently written tests can escape it. Four earlier clauses explicitly place a count, positivity and nonidentity on the literal \(n\) together. These occur in BBGrowth, BBMiddle, bb_lower and bl_cut. Of these only BBGrowth, BBMiddle and bl_cut explicitly combine a nonunit endpoint with a middle scan and index total. A different use of the same letter, as in [single_parity](../single/RHSingleParity.lean#L37), has \(1+n=0\). There \(n\) denotes the negative unit. The lower bound of two on \(J\) in [BPyResult](../bsd-paired-powers/BPyReturn.lean) concerns a band parameter. Neither supplies a bound on the second scan at a general endpoint. The [workspace search](../verification/bsd-moving-support/search.txt) also includes Lean sources outside the replayed imports. A search of statements cannot rule out a new mathematical argument.

[bzb_direct](BZbDirect.lean#L20) obtains the support results from the original [polar_select](../polarization/RHPolarSelection.lean#L46) input. [bzb_return](BZbReturn.lean#L24) includes the previous results and the simultaneous restrictions for that same solution. The membership rule is applied after proving the conclusion. [bzb_model](BZbModel.lean#L21) gives the closed instance. No earlier source is modified.

The unchanged [BUStep](../bsd-general/BUClaim.lean#L32) isolates the remaining work. At depth zero the empty chain exists and the double-total estimate on the original coefficient is still needed. At every successor one must prove that the signed estimate holds exactly when the preceding family admits an independent enlargement. The results above neither assume these implications nor establish them.


### Reproduction

The [guarded build](../verification/bsd-moving-support/build.txt) covered 3,300 modules. The [empty-kernel replay](../verification/bsd-moving-support/replay.txt) checked 13,838 declarations and 10,931 theorem statements, compared all three binder domains to the original datum and rejected a corrupted return proof. The general return uses 10,586 declarations and 8,490 theorems without the concrete model or Nat. The [axiom reports](../verification/bsd-moving-support/axioms.txt) cover 51 new theorems and 18 definitions. The checker uses the inherited Lean kernel and foundational declarations. The [upstream checks](../verification/bsd-moving-support/upstream.txt) and [62 package tests](../verification/bsd-moving-support/tests.txt) passed. The [inventory comparison](../verification/bsd-moving-support/inventory.txt) matched the saved evidence. The [recorded manifest](../verification/bsd-moving-support/summary.json) lists the sources and the sizes of the checked proof dependencies. The finite examples are separate Python checks.

Run from the compact-dual root with the shared guard in place. The cached replay verifies each source, import and object hash first.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-four-columns/test_four_columns.py -v
python3 -B bsd-moving-support/check_moving_support.py --build
python3 -B bsd-moving-support/replay_checked.py
python3 -B bsd-moving-support/check_moving_support.py --inventory
python3 -B bsd-moving-support/review_conjunctions.py --ledger previous --full
python3 -B bsd-moving-support/review_conjunctions.py --ledger current --full
python3 -B bsd-moving-support/review_moving_support.py > verification/bsd-moving-support/review.txt
python3 -B bsd-moving-support/test_moving_support.py -v
```
