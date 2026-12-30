# Independence and the signed totals at the same nonunit

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The locked datum forces a joint restriction on which prime powers can carry the signed total and on the number of marked positions their readings detect. It also gives an example showing why checking the restrictions one endpoint at a time cannot settle the limiting question.

## Can a late failure coexist with a free direction?

Yes, if the equation can be chosen after the endpoint. Start with [BZfChallenge](BZfChallenge.lean#L31) and its proof [bzf_challenge](BZfChallenge.lean#L47). In ordinary coordinates the starting equation is \(y^2=x^3+8\). The proof uses the free direction already supplied by [bxz_example](../bsd-scale/BXzRestrict.lean#L49).

Fix an exclusion \(r>0\), any cutoff \(b\) and any multiplier \(m\ge 2\). There is a prime \(p>b\), with \(p\ge m+2\) and \(p\nmid r\), and a scaled equation with its own actual mask. On this **one** equation, all the following hold.

* There is a free direction at depth one. The scaling preserves the independence test and separately preserves fading at every depth.
* At \(p\) the two consecutive last weights are \(p-1\) and \(p-2\). The gap is one. Each weight is at least \(m\) and each multiplied by \(m\) is at most \(p^2\). These are the simultaneous conditions of [BZcMoment](../bsd-polynomial-support/BZcMoment.lean#L31).
* The depth-one double total satisfies \(2T(p)=p^2+p\). Thus \(mT(p)>p^2\). [BZfWindow](BZfWindow.lean#L31) includes the actual first crossing and the nonzero signed readings established below.
* The same presentation works at **every prime** \(n\le p\) for each multiplier \(2\le a\le n-2\) and each exclusion avoided by \(n\).

The scale is chosen to cover all indices through \(p\). In particular \(p\) divides the new mask. The exclusion \(r\) is chosen **before** the new mask. This result does not assert failure at primes coprime to that mask. The fading test [BOThin](../bsd-order/BOThin.lean#L20) allows a different cutoff for each fixed equation and multiplier. No fixed equation has been shown here to fail at arbitrarily late endpoints.

The [finite checks](test_strides.py) separately test primes outside the actual mask. On the original equation at \(n=83,\ m=17\), the last weights are \(82,81\), the total is \(-425\), and \(17\cdot425>83^2\). The least multiplier is \(95=5\cdot19\). The free position \((-7/4,13/8)\) gives a signed difference of 138 at spacing 5 and 65 at spacing 19. A second check scales only through \(p-1\) at each prime from 5 through 53 and tests \(m=3\). These are finite Python calculations. The universal Lean result above uses a covered endpoint.

## Which restrictions meet?

The [review](review_live_columns.py) follows theorem types and definition bodies in the checked kernel. It prints the input binders reaching each measurement separately. The scoped source index preserves distinct quantified variables and alternatives. It is a search aid. A hit in a premise or an equivalence need not supply a proof of that condition.

In the [predecessor review](../verification/bsd-live-columns/prior.txt), 600 of 6,437 matched BSD declarations have a branch forcing a variable named \(n\) to be at least two. Of those, 25 read a double total or a signed crossing at that same variable. Two also reach the rank test and a total or growth test. The review checks other variable names and wider domains too.

* [BDrRead](../bsd-line-recovery/BDrRead.lean#L27) uses exactly two to recover the depth. The resulting comparisons transfer the tests between presentations.
* [BZbJoint](../bsd-moving-support/BZbJoint.lean#L32) uses every nonunit. Write \(T,S,W\) for the double total, middle scan and last weight. A prime on a letter denotes the next divisor pass. At the very same \(n\), \(W=W'+q\) and \(T+S+q=T'+S'\). Consequently \(T'-T=q+S-S'\). The middle difference has a fixed value, and the bound on \(q\) alone gives no estimate for it.
* [BBLayer](../bsd-block/BBLayer.lean#L33) deserves separate attention. Write \(Z=T+S+W\) for the index total. The nonunit inequality in [BBGrowth](../bsd-block/BBGrowth.lean#L20) becomes \(r\le W\). [BBMiddle](../bsd-block/BBMiddle.lean#L19) tests the size of \(Z-S=T+W\) against \(n^2\). The upper bound on \(W\) by itself leaves the size of \(T\) unsettled.

## A signed reading forced by each required prime

Fix the equation, mask and depth \(i\). Use the actual divisor row \(G\) at that depth. At a failed square test let \(t\) be the least multiplier from [BZdCross](../bsd-signed-support/BZdCross.lean#L30). Let \(U\) keep the indices of \(G\) supported on prime divisors of \(nt\), allowing all exponents.

For each prime \(p\mid t\), deleting \(p\) changes the restricted double total by a nonzero signed amount \(z\). Write \(Y_j\) for the double total obtained by putting \(U(d)\) at \(p^j d\) and zero elsewhere, always stopping at the same \(n\). In ordinary notation [bzf_bound](BZfBound.lean#L36) and [bzf_cross](BZfCross.lean#L37) give

\[
  0<|z|\ \le\ 2^i(1+2p)\max_{1\le j\le i+2}|Y_j|.
\]

[bzf_walk](BZfWalk.lean#L58) derives the deletion from the original local coefficient and the successive divisor passes. Each signed difference needs one more stride and can at most double the bound. [BZfPeak](BZfPeak.lean#L45) chooses an attaining nonzero reading **before** quantifying over the marked lists.

Looking at the first stride alone loses information. At depth one on \(y^2=x^3+7x-6\), with \(n=79\) and \(m=28\), the total is \(-225\), the two weights are \(63,62\), and \(t=55\). Removing 5 changes the supported total from \(-332\) to \(-112\). The three readings at spacings \(5,25,125\) are \(0,55,0\). The [finite tests](test_strides.py) also check a composite endpoint. These computations supply no premise to Lean.

## Multiplicity and the remaining implication

Take two marked lists whose lengths sum to \(i\). If their actual intersection has length \(q\), [bzf_union](BZfCopies.lean#L69) gives \(s+q=i\). Outside one fixed set of prime divisors, the empty reading less the union reading is exactly \(s\) copies of the signed stride. A nonzero stride uniquely determines that count.

[BZfMute](BZfMute.lean#L30) tests whether a specified multiplicity eventually disappears from first crossings at simultaneous endpoints, allowing a fixed prime exclusion for each multiplier. [bzf_classify](BZfClassify.lean#L30) proves that a multiplicity \(a\) disappears exactly when the row fades or \(a\ne s\). [BZeLarge](../bsd-full-support/BZeLarge.lean#L31) provides a required prime outside the combined exclusions whenever a sufficiently late crossing exists.

[bzf_rank](BZfRank.lean#L30) detects independence by testing every allowed one-pair replacement on both lists. [bzf_moment](BZfMoment.lean#L22) supplies late nonzero readings even if all crossings cease. [bzf_obstruction](BZfRank.lean#L58) identifies the conjunction of independence and failure to fade with the persistence of the full count on every such replacement for a suitable pair of lists. Ruling this out for a **fixed** equation is still needed. The converse, deriving independence from fading, also remains open.

## Verification

[bzf_direct](BZfDirect.lean#L20) and [bzf_return](BZfReturn.lean#L25) use the input of [polar_select](../polarization/RHPolarSelection.lean#L46). [bzf_model](BZfModel.lean#L21) supplies a closed instance. The direct comparison is independent of the rank predicates. Only the aggregate adds [BZfJoint](BZfJoint.lean#L30) and the scaled example. The checker retains the earlier proofs and replaces the three entry wrappers. The audit checks [axiom reports](../verification/bsd-live-columns/axioms.txt), input types, inherited dependencies, and the signed comparisons in the new proof.

Run from the compact-dual root under the repository's shared Lean guard.

```sh
python3 -B bsd-live-columns/check_live_columns.py --build
python3 -B bsd-live-columns/replay_checked.py
python3 -B bsd-live-columns/check_live_columns.py --inventory
python3 -B bsd-live-columns/review_live_columns.py
python3 -B bsd-live-columns/test_live_columns.py -v
```
