# Where does the freedom enter?

The first choice in the [rank question](../bsd-general/BUClaim.lean#L20) is which two observations to compare. For each integral pair $A,B$ we ask about closure of the rational points under the line rule, and about the signed double sum after each divisor pass. The datum lets us make both observations. I found no theorem selecting this pair of observations uniquely or identifying their success conditions.

## What is fixed

1. [polar_select](../polarization/RHPolarSelection.lean#L46) fixes both tables up to pointwise agreement, at the same diagonal. For the marked frame the [projected cubic](../bsd-block/BBProjection.lean#L22) reads the same discrepancy $x^3+Ax+B-y^2$ at a rational pair and in the cells counted at a prime. The choice of a short cubic and a marked frame is explicit.
2. [bu_mask](../bsd-general/BUMask.lean#L25) fixes $h=6(4A^3+27B^2)^2$ up to agreement. [bu_start](../bsd-general/BUProduct.lean#L30) supplies $F(1)=1$ for the original product $F$. The [prime equations](../bsd-block/BBUnique.lean#L17) alone are homogeneous and admit the zero row. Their conjunction with normalization, the supplied labels and the requirements of `BOData` gives [uniqueness](../bsd-block/BBUnique.lean#L26).
3. [biv_joint](../bsd-inversion/BIvJoint.lean#L47) applies the restrictions to **one candidate**. Every normalized presentation satisfying those equations agrees on positive inputs. At a prime the depth is already determined by the difference of the values after the divisor passes. At the same depth every total agrees. Changing row representatives cannot tune the sign or the size of a total.
4. [blf_joint](../bsd-lifts/BLfJoint.lean#L25) supplies a point **inside** a nonempty earlier span, with both signs over a finite interval of observations. Given a free extension, [blf_lift](../bsd-lifts/BLfLift.lean#L23) can match its old point through any fixed prime bound. The lift may change with the bound. Each fixed lift separates outside a finite set. The quantifiers here matter. [BSimRun](../bsd-simultaneous/BSimRun.lean#L24) keeps freedom over the updated span as an explicit condition.
5. Even for fixed marks the counts can lose information. In the family studied in [bmk_compare](../bsd-remainders/marks/BMkCompare.lean#L21), deleting either of two different cells gives the same remaining count at each retained prime and different index sums. This example uses the indicated family and its point hypotheses. It illustrates why equating counts cannot identify arbitrary marked positions.

## Reading the conjunctions

The [review program](review_magnitude.py) follows definition dependencies and theorem types separately from proof bodies. For each pair of predicates it finds the statements that reach both and have no proper dependency that already reaches both. This filters out a later result that merely carries an earlier conjunction forward. It can miss a proof using different terminology or a useful extra restriction in a later result. The [index](../verification/bsd-magnitude/review.txt) is a guide to reading the statements, with no claim of logical independence.

For `BUIndependent` and `BOThin` these are the 13 places to check first.

| Statements | What their conjunction actually gives |
|---|---|
| [BUClaim](../bsd-general/BUClaim.lean#L20) | Defines the requested equivalence. |
| [BGdSame](../bsd-grids/BGdSame.lean#L25), [BIvJoint](../bsd-inversion/BIvJoint.lean#L24) | Transport the two tests under the same changes of presentation. Each test agrees with itself on the other presentation. |
| [BLCompare](../bsd-affine/BLCompare.lean), [bam_joint](../bsd-amplification/BAmJoint.lean#L25) | Give criteria on common data. The signed bound on the chosen progression in `bam_joint` occurs inside an equivalence with fading. The implication from independence supplies this equivalence, leaving the bound to prove. |
| [BBLayer](../bsd-block/BBLayer.lean), [BSpTest](../bsd-spacing/BSpTest.lean) | [BBGrowth](../bsd-block/BBGrowth.lean) controls a weight and a one-sided difference on restricted indices. [BBMiddle](../bsd-block/BBMiddle.lean) needs a two-sided square bound on all late indices. The [small sum](../bsd-spacing/BSpSmall.lean) sufficient for a further pass is a separate hypothesis from the marks. |
| [BPoEight](../bsd-poles/BPoEight.lean#L32), [BInSeed](../bsd-intersections/BInSeed.lean#L20) | Give one independent direction for the specific cubic with constant 8. [BCuOutput](../bsd-cube/BCuOutput.lean) uses fading as a hypothesis for further conclusions. |
| [bcn_pick](../bsd-center/BCnMark.lean), [bcn_sample](../bsd-center/BCnSample.lean), [bsp_pick](../bsd-spacing/BSpSame.lean) | Supply marks, comparisons with [slices](../bsd-slices/BSlActive.lean) and equivalent sample tests. The [marked column](../bsd-spacing/BSpSame.lean) invokes further fading in its premise. |
| [bex_checks](../bsd-excursion/BExChecks.lean#L40) | Characterizes a first direction by joint checks at all positive depths. In [BSzGrid](../bsd-saturation/BSzGrid.lean) the unconditional thin row is a retained constant on selected indices. It differs from the original signed layer. |

For `BUAdvance` and `BOThin` there are five initial statements. [BUStep](../bsd-general/BUClaim.lean#L32) states the missing step. [bcn_marks](../bsd-center/BCnMark.lean), [bcn_sample](../bsd-center/BCnSample.lean), [bop_slice](../bsd-opposite/BOpSlice.lean) and [bsp_span](../bsd-spacing/BSpSame.lean#L91) give marked, sampled or restricted readings. In particular, `bsp_span` supplies arbitrarily many marks inside one extension. Their number alone cannot certify repeated freedom over successive spans.

The review also follows `BUFree` directly. A useful later conjunction is [blf_test](../bsd-lifts/BLfTest.lean#L21). A point of the old span suffices to **test** any layer, once a nonempty selection is supplied. The test still asks for a single cutoff at each magnification and the bound at every later allowed observation. Supplying observations does not discharge the bound.

## What would establish the goal

The [local manuscript](../../papers/bsd-compact-dual/tex/main.tex#L324) gives a common-rank argument for two evaluations on one underlying span under the stated radical condition. Its [BSD application](../../papers/bsd-compact-dual/tex/main.tex#L614) appeals to agreement at the local nodes. The Lean checks above make local agreement and the normalization precise. To use that argument for the fixed internal goal one would still need to prove that the two tests read out the same rank. Adding such an identification as a hypothesis would assume the part in question.

[bu_step](../bsd-general/BUClaim.lean#L37) gives a direct way to look for the missing result. The empty chain exists for every equation. The first required implication is therefore unconditional signed cancellation at depth zero. For each actual layer $G$, one more divisor pass must give a small double total exactly when an additional independent step is possible. The [magnitude calculation](README.md) rules out a shortcut through taking absolute values before the scans. It does not rule out cancellation in the signed sum.
