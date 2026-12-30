# What the marks force in the signed totals

[The general internal equality](../bsd-general/BUClaim.lean#L26) remains open. The new [public theorem](BGeReturn.lean#L110) has the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). Its [conclusion](BGeReturn.lean#L24) includes the previous [harmonic and trial results](../bsd-harmonic-sign/BHsReturn.lean) and examines both tests on the same curve, coefficient, depth and marked positions.

## Start with one question about the existing rows

Fix the coefficient $F$ supplied by [BUCoeff](../bsd-general/BULocal.lean#L26), let $D$ denote the existing divisor pass and write $G=D^i F$. At the requested depth $j=i+1$ the actual row is $D G$. Which part of its double total comes from divisors whose prime factors divide a fixed positive $t$?

Use [BFsInside](../bsd-finite-support/BFsBase.lean#L34) to keep exactly those indices in $G$, including 1. Write $S_t G$ for the resulting row and $C_t G$ for its complement. Apply $D$ after splitting. Every divisor in every original scan contributes exactly once. Neither restriction truncates the observation endpoint.

For any row $V$ let $T_V(n)=\sum_{d=1}^n (n+1-d)V(d)$. The notation $R_i(t)=a/b$ below means that the cleared difference

$$
 b\,T_{D(S_t G)}(n)-a\,T_1(n),\qquad T_1(n)=n(n+1)/2,
$$

is the total of a row satisfying [BOThin](../bsd-order/BOThin.lean#L20). In ordinary notation that difference is $o(n^2)$. Lean uses the same signed boxes as the original question. [BGeRate](BGeBase.lean#L34) and [BGeRead](BGeWalk.lean#L32) express the subtraction before summation. [bge_measure](BGeMeasure.lean#L21) proves the displayed identity at every endpoint. [bge_rigid](BGeUnit.lean#L86) proves cross multiplication for any two readings with count numerators and denominators. The positive denominator is essential when interpreting the pair as a ratio.

## What can vary

* [bge_supply](BGeSupply.lean#L23) constructs positive readings for every finite prime support and two successive passes. The support is an observation chosen for the proof. The theorem quantifies over **all** positive $t$.
* The support of 1 gives rate 1. A repeated prime changes nothing. For $p$ prime with $p\nmid t$, [bge_fresh](BGeFresh.lean#L30) forces

$$
 R_i(pt)=R_i(t)\left(\frac p{p-1}\right)^i
 \begin{cases}
    p/N_p & p\nmid h,\\
    1 & p\mid h.
 \end{cases}
$$

Here $h$ is the original mask and $N_p$ the projective count of this same equation. The proof [moves the cut through the passes](BGeShift.lean) and [restores the original column](BGePrime.lean) using the existing two-stride recurrence. The [period calculation](BGePeriod.lean) bounds its signed residual. This does not assume convergence of an infinite product.

* Let $m$ count positions from 1 through $t$ sharing no prime with $t$. The two readings in [BGePair](BGePair.lean#L22) have representatives $a/b$ and $(ta)/(mb)$. The [existing count](../bsd-opposite/BOpDensity.lean#L21) multiplies $m$ by $p$ for a repeated prime and by $p-1$ for a fresh prime. Thus $R_{i+1}(t)/R_i(t)=t/m$ independently of the curve. For any requested $k$, [bge_every](BGeSupply.lean#L54) supplies one $t$ with $km\le t$ before choosing the equation or pass. This growth factor cannot distinguish ranks.

## The restrictive conjunction at a single prime

At any retained prime, [bge_exact](BGeSingle.lean#L49) runs in **both** directions. A proposed count $d$ gives the rate $p^j/(d(p-1)^i)$ on powers of $p$ exactly when it is the projective count. The proof cancels the same powers in the unique rate.

Now take an existing [BCeTrial](../bsd-cell-return/BCeTrial.lean) at depth $j$. It imposes [BUFree](../bsd-general/BUSpan.lean) at each position. It allows the recorded ordinates to fail the point test. Choose a box covering the coefficient pair and marks and a retained prime satisfying the existing width test. If $a$ affine hits remain after removing the marked cells and $b$ marks fail, [bge_misses](BGePick.lean#L21) gives

$$
 d=a+j+1=N_p+b.
$$

The width test is used to count distinct cells and reflect the equation back to those same positions. The candidate in [BGeTerms](BGeTerms.lean#L21) uses only the remaining count, the number of marks, and the two prime powers. It does not use fading. [bge_pick](BGePick.lean#L70) and [bge_joint](BGeJoint.lean#L37) prove the following on the same trial, with $v=p^j$ and $u=d(p-1)^i$.

| Given | What is equivalent |
| --- | --- |
| A bounded trial and an eligible prime | The marks realize the proposed independent chain exactly when $D(S_p G)$ has rate $v/u$. |
| That realization | Fading at $j$ is equivalent to $D(C_p G)$ having rate $-v/u$. |
| That complementary rate | Fading at $j$ is equivalent to realization of the marks. |

[bge_rank](BGeRank.lean#L21) quantifies over the trial, box and prime. For a nonzero mask, existence of a trial with the positive reading is equivalent to the original independence test at $j$. The proof supplies the box and eligible prime from any actual chain. In the reverse direction it recovers the points on the given span enlargements. Existence of a trial is substantive, as [bce_freedom](../bsd-cell-return/BCeFreedom.lean) already gives double negation of independence from one.

## Why the span condition matters

[bge_points](BGePick.lean#L38) isolates the exact content of the positive reading for a bounded list with distinct abscissae. It recovers the point equations at all the listed positions. No span assumption enters this theorem.

[bge_origin](BGeOrigin.lean#L21) tests the missing condition on a whole family. Take $y^2=x^3+Ax$ with $A\ne0$ and mark $(0,0)$. The proof supplies a nonzero mask, a covering box and an eligible prime. At **every** eligible prime the mark predicts the actual contribution at depth one. Yet no family admits even a trial with this single mark. The [prior exclusion](../bsd-removal/BVOrigin.lean#L49) rules out a pick, and any such trial would become a pick because the origin is a point. This excludes a proposed shortcut for a fixed list. It says nothing against the existence of other independent marks on the same equation.

## What remains

For any fixed $t$, [bge_layer](BGeLayer.lean#L22) identifies the required opposite contribution on the remaining indices. The positive contribution is always present. To infer fading from an actual chain one still needs the complementary estimate. To infer independence from fading one must obtain a trial with the required span exclusions and successful marks. The known count determines the positive rate even when no trial has been supplied. Neither choosing the support nor equating the two occurrences of the count supplies these implications.

The ordering of the quantifiers matters. Each fixed $t$ allows its own threshold in the thinness test. At any finite endpoint one can cover every index up to that endpoint by choosing $t$ afterwards. The complementary sum then vanishes at the endpoint. This does not settle the eventual negative contribution required for a fixed $t$. The initial thinness question at depth zero is separate. No external interpretation of the internal rank or analytic continuation is used here.

## Checks

[Finite readings](readings.py) compare 96 splits at 96,096 endpoints, including zero. For $y^2=x^3-x+1$ at 5, the grid gives seven affine hits. Removing $(0,1),(1,1)$ leaves five and gives $25/32$ at the second pass. Replacing the second mark by $(1,0)$ leaves six and gives the wrong prediction $25/36$. These grid examples do not assert the span exclusions.

All new Lean modules import only the [preceding result](../bsd-harmonic-sign/BHsReturn.lean) and its own modules. The [model](BGeModel.lean) uses the existing closed instance. The [checker](check_grid_rate.py) compares the inherited declarations and proof dependencies, checks the original binder domains and excludes dependencies on rank from the growth calculation. The [review](review_grid_rate.py) expands statements where the independence and growth tests meet, including assumptions inside larger conjunctions.

Run from the compact-dual project root.

```sh
python3 -B bsd-grid-rate/check_grid_rate.py --build
python3 -B bsd-grid-rate/replay_checked.py
python3 -B bsd-grid-rate/test_grid_rate.py
python3 -B bsd-grid-rate/readings.py
python3 -B bsd-grid-rate/review_grid_rate.py
```

The two Lean steps use the shared guard. The replay verifies all object hashes and runs a fresh kernel driver. The [build](../verification/bsd-grid-rate/build.txt), [replay](../verification/bsd-grid-rate/replay.txt), [tests](../verification/bsd-grid-rate/tests.txt), [readings](../verification/bsd-grid-rate/readings.txt), [datum checks](../verification/bsd-grid-rate/audit.txt) and [dependency review](../verification/bsd-grid-rate/review.txt) are separate records.
