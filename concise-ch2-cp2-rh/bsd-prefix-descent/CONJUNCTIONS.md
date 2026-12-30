# Which joint conditions are already proved?

Fix one equation, its omission mask and the original coefficient row.
Write $I_s$ for independence and $F_s$ for fading at the same depth.
A proof of $W_s \iff (I_s \land F_s)$ gives both conclusions from a witness.
To infer $I_s \iff F_s$ by this route one needs a way to obtain the witness
from **each** condition separately. The distinction matters in the files below.

The [index](review_prefix_descent.py) traces theorem **types** through definition
bodies. For each of the pairs below it keeps a declaration that reaches both
tests only when no earlier declaration in that statement already reaches both.
The [coverage test](test_prefix_descent.py) checks the union of these lists.
This catches nested conjunctions hidden behind a defined name. It does not
decide what follows from all the theorems together.

* BUIndependent with BOFades
* BUIndependent with BOThin
* BUAdvance with BOThin

| Where to inspect | What the conditions actually supply |
| --- | --- |
| [BUClaim](../bsd-general/BUClaim.lean#L20), [BUStep](../bsd-general/BUClaim.lean#L32) | These are the original equality and its one-step form. The latter includes the initial growth bound. Both are questions. |
| [BGdSame](../bsd-grids/BGdSame.lean#L25), [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) | Agreement of representatives fixes the coefficient, the layer and the two tests separately. It does not make the different tests equal. |
| [BLCompare](../bsd-affine/BLCompare.lean#L22), [BBLayer](../bsd-block/BBLayer.lean#L33) | Realization and closure are separate tests. In BBLayer a positive independent depth gives BBGrowth, while fading is equivalent to BBMiddle. Check the different conclusions and depth variables. |
| [bge_rank](../bsd-grid-rate/BGeRank.lean#L21), [bsr_fixed](../bsd-span-growth/BSrThree.lean#L67), [bsr_match](../bsd-span-growth/BSrMatch.lean#L74) | The supported rate is available at the matching depth. In bsr_match the rate on the complementary positions joins it in the clause for independence **and** fading. To obtain fading from independence alone one still needs the complementary rate. |
| [bsq_joint](../bsd-square-return/BSqJoint.lean#L23), [bgb_joint](../bsd-gate-balance/BGbJoint.lean#L41), [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33), [bsx_joint](../bsd-span-tests/BSxJoint.lean#L23) | Here a joint witness is equivalent to a conjunction. Producing that witness from only one side would be new content. In particular the trials in bsq_joint range over arbitrarily late primes. |
| [bgb_rank](../bsd-gate-balance/BGbRank.lean#L33), [bgb_zero](../bsd-gate-balance/BGbRank.lean#L59) | The positive and negative rank-one cases each retain a separate fading conjunct, at a potentially different depth. Splitting cases on rank leaves that conjunct to prove in both cases. |
| [bmd_rank](../bsd-depth-mass/BMdRank.lean#L40), [bws_rank](../bsd-depth-signs/BWsRank.lean#L47), [bsq_rank](../bsd-square-return/BSqRank.lean#L32) | These use fading as a premise. The first two still require the corresponding run to obtain independence. The last also needs the specified trial on the same data. |
| [bam_joint](../bsd-amplification/BAmJoint.lean#L25), [bjt_pair](../bsd-prime-recovery/BJtPair.lean#L34), [bex_checks](../bsd-excursion/BExChecks.lean#L40) | A pick yields geometric and finite arithmetic conditions. Look inside the final equivalence in bam_joint, the transfer between supported and full rows in bjt_pair, and the conditional fading premise of BExJoint in bex_checks. |
| [BSpTest](../bsd-spacing/BSpTest.lean#L22), [bsp_pick](../bsd-spacing/BSpSame.lean#L80), [bsp_span](../bsd-spacing/BSpSame.lean#L91) | A signed prefix bound suffices for fading. The mark and span clauses produce local information and implications conditional on fading. They do not supply that prefix bound. |
| [bcn_marks](../bsd-center/BCnMark.lean#L34), [bcn_pick](../bsd-center/BCnMark.lean#L57), [bcn_sample](../bsd-center/BCnSample.lean#L43), [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | Remaining cells identify a prime power or permit sampling and slice comparisons. A sampling equivalence still requires the bound at the sampled endpoints. |
| [BPoEight](../bsd-poles/BPoEight.lean#L32), [BInSeed](../bsd-intersections/BInSeed.lean#L20), [BClPair](../bsd-cancellation/BClPair.lean#L38) | These concern the specific cubic with constant eight. BClPair even has free and dependent points passing the same mark tests. None supplies a growth bound for every nonsingular equation. |

## The restriction to retain

In [BUFree](../bsd-general/BUSpan.lean#L41), the predecessor is fixed
before testing **every** new position in the span. At the next depth the
whole enlarged family becomes the predecessor. A list built in one span
can reproduce the finite losses at many depths. Its members cease to be
new over that enlarged family. [bsr_flat](../bsd-span-growth/BSrSingle.lean#L58)
establishes this directly.

In [BPzMark](BPzLayer.lean) every selected first prime power acts on the
same pair of continuations. The growth comparisons return to the original
depths $i$ and $i+1$. The [joint estimate](BPzLoss.lean#L76) identifies
the cancellation required if descent fails. It makes no deduction of the
loss estimate from the existence of the pick.

The next missing implication can be stated without any auxiliary comparison.
At depth zero the empty chain always exists. Its growth counterpart needs
the bound on the initial double total. At a successor the question is
exactly [BUStep](../bsd-general/BUClaim.lean#L32).
