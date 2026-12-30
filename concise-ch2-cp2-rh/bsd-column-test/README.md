# Which restriction does a common prime impose?

[The general equality](../bsd-general/BUClaim.lean#L26) remains open. This package tests what is gained by demanding that the strict span enlargement, its full finite multiplicities, the signed prime entry and a pair of jumps through any prescribed depth all occur **at the same prime**.

## What was fixed already?

* [bu_mask](../bsd-general/BUMask.lean#L25) fixes the mask up to row agreement. [bu_reading](../bsd-general/BUReading.lean#L35) supplies the coefficients and their local laws. [bo_replace](../bsd-order/BOThin.lean#L50) permits any actual reading at the specified depth in the test for fading.
* [BUSpan](../bsd-general/BUSpan.lean#L19) quantifies over every closed family containing the old positions and the new one. [BUFree](../bsd-general/BUSpan.lean#L41) asks for a strict decrease above the old positions for **every** new challenger. [bxw_base](../bsd-uniform-span/BXwBase.lean) already gives lists of arbitrary finite size inside a nonempty old chain. List size alone cannot certify a new direction.
* [bzk_rank](../bsd-finite-span/BZkRank.lean#L57) identifies a joint test with independence at $k$ **and** fading at $j$ for positive $k$. Taking $k=j$ retains both conjuncts. [bu_step](../bsd-general/BUClaim.lean#L37) separates the initial bound from the successor equivalence.

A [wider source search](../verification/bsd-column-test/search.txt) found one additional file naming independence. [BMkResult](../bsd-remainders/marks/BMkReturn.lean#L21) contains an instructive family. On the same curve the mark at $(0,0)$ is dependent and another mark is free. Removing either mark leaves the same count and the same first divisor coefficient at every retained prime. The marked cells and remaining sums of cell indices differ. This shows why the remaining count alone cannot identify which mark was free. It does not compare the ranks of two different curves. All nine [separate branch tests](../verification/bsd-column-test/marks.txt) use that branch's saved evidence. Its proof is outside this package.

The choice to compare line closure with growth of double sums is part of the question. The local proofs below require no assumption that those two measurements agree. The general input remains the one positive entry and the two return conditions of [polar_select](../polarization/RHPolarSelection.lean#L46).

## Checking the successor conjunctions

The [statement review](../verification/bsd-column-test/review.txt) finds five innermost places where `BUAdvance` and `BOThin` occur together after expanding definitions. Here is what their logical forms allow.

| Location | What the other restrictions supply |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L32) | States the base and successor requirements. The theorem immediately below proves equivalence to the curve claim. |
| [bcn_marks](../bsd-center/BCnMark.lean#L34) | Fixes a marked column. The [active slice](../bsd-slices/BSlActive.lean#L21) transfers fading between readings. Its descent clause assumes later fading and a side condition. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | Independence or an advance makes a sampled test equivalent to fading. The sampled bound is still required. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | Produces a small coefficient on a slice. Passing back to an earlier fade uses later fading and a side condition. |
| [bsp_span](../bsd-spacing/BSpSame.lean#L91) | Supplies lists and columns. The clause giving additional common signs takes a fade as an antecedent. |

This checks which implications are present in these statements. It leaves open what a further proof using their conjunction could derive.

## Fixing the prime in the span and sign tests

In [BXqSpan](BXqSpan.lean) first fix the challenger $y$ and the number $k$ of centers. Choose **one** list of centers before the old box $s$, the depth $E$ and the finite exclusion $t$. On one prime outside the exclusion demand all of the following.

1. [BXwGrid](../bsd-uniform-span/BXwGain.lean) gives the old and enlarged markings on the actual maximal box. It works for every admissible old marking and every divisor layer. An old charge $a$ becomes $b$ with $b+1=(k+1)(a+1)$. New hits lie in a smaller span that cannot recover $y$ over the old family.
2. [BXqGrid](BXqGrid.lean) reads the signed complement of the affine count and tests that column. [BXqLink](BXqLink.lean) relates the first negative entry to every layer up to $E$.
3. [BLjPair](../bsd-sign-return/BLjPair.lean#L25) requires actual negative second differences of the signed totals at one of the same two consecutive powers through $E$.

Write $S(F)$ for [BXqSupply](BXqSpan.lean), meaning that after every finite prime exclusion some remaining column of $F$ contains a negative power. Here $F$ is always the original `BUCoeff` of the equation.

[bxq_span and bxq_rank](BXqRank.lean) give the exact cost of imposing these restrictions together. For a closed family and live seed the test is equivalent to freedom over that family and $S(F)$. For $i=j+1$ it gives

$$
\left(\exists C,x,\quad \mathrm{Chain}_j(C)\ \land\ \mathrm{Live}(x)\ \land\ \mathrm{BXqSpan}(C,x)\right)
\quad\Longleftrightarrow\quad
\mathrm{BUIndependent}(i)\ \land\ S(F).
$$

In the forward direction take one center and the empty marking. The positive charge yields an actual point witnessing strict decrease. Taking $y=x$ also supplies the signs beyond any exclusion. In the reverse direction the old marking test and the column comparison each hold off a finite set. Combine the exclusions **before** using $S(F)$. This keeps the same prime for all the tests. The additional sign condition has no depth parameter. One eventual quadratic bound at layer zero, or fading at any single layer, suffices for it. Neither has been assumed to hold for all equations.

## Reading the sign from one grid

At a retained prime let $c$ be the number of affine hits and write $a=p-c$. With the extra point included this is $p+1-N_p$. The original coefficient supplies $u_0=1$, $u_1=a$ and $u_{j+2}+pu_j=au_{j+1}$ on the powers of $p$.

[bxq_test](BXqTest.lean) proves both equivalences

$$
(\exists j>0,\ u_j<0)
\quad\Longleftrightarrow\quad
(a<0\ \lor\ a^2<4p)
\quad\Longleftrightarrow\quad
\text{the first negative occurs by }4a^2+2.
$$

* If $a<0$, the prime itself works. When $a\ge 0$ and $a^2\ge 4p$, [bxq_large](BXqLarge.lean) propagates nonnegativity and $2u_{j+1}\ge a u_j$.
* For $a\ge 0$ and $a^2<4p$, suppose the column stays nonnegative through $L+2$, with $L=4a^2$. For three successive terms $x,y,z$, expand $(ax-2y)^2$ and use $z+px=ay$. The integral gap gives $x^2+4xz\le4y^2$. Also $y\le ax$. Putting $g=4a$ gives $x(y+gz)\le y(gy)$.
* [bxq_descent](BXqDescent.lean) propagates $g u_{i+1}+i u_i\le L u_i$ by cross multiplication. Nonnegativity through the following term forces $u_i>0$ throughout the required range. At $i=L+1$ this is impossible.
* [bxq_link](BXqLink.lean) gives one finite exclusion for the chosen $E$. Beyond it, a first negative by $J$ in the original column implies a first negative by $J+1$ in every layer through $E$. The paired jump result locates the possible first negatives at the original first power or its immediate successor.

For example, $y^2=x^3+2x$ at $p=5$ has one affine hit, giving $a=4$. The column starts $1,4,11,24,41,44,-29$. The first negative is at exponent six. The bound of 66 suffices without being sharp. [readings.py](readings.py) checks this and three other grids. Its synthetic examples are separate and provide no proof data.

## Returning to the full signed totals

For the original row write $T(n)=\sum_{m=1}^n(n+1-m)F(m)$. [bxq_joint](BXqJoint.lean) takes any finite exclusion, depth $E$, scale $K$ and cutoff $r$. It supplies a surviving prime with the grid test and paired jumps **or** an actual positive $n\ge r$ with $|T(n)|>Kn^2$. This is an inclusive disjunction.

[bxq_either](BXqPeaks.lean) first uses the previous magnitude estimate on the row with finitely many primes removed. A surviving zero entry already passes the grid test. Positive loss at a magnitude peak gives a negative prime power. With zero loss the signed peak itself is large. [bxq_transfer](BXqTransfer.lean) fixes a bound for this restricted row before the endpoint $N$ is chosen, using only bounds for the original totals through the very same $N$. [bxq_pad](BXqSpike.lean) covers the initial segment once and recovers a violating original endpoint past the requested cutoff.

The alternative does not supply a bound. Even one fixed bound $|T(n)|\le Kn^2$ eventually gives only the prime witnesses here. [BOThin](../bsd-order/BOThin.lean#L20) requires **every** positive multiplier $m$ to satisfy $m|T(n)|\le n^2$ at **every** sufficiently late endpoint. At depth zero the empty chain exists without premises. This all-endpoint estimate at depth zero and the two successor implications in [BUStep](../bsd-general/BUClaim.lean#L32) remain open.
## Verification

* [bxq_direct](BXqDirect.lean) starts with the literal input of [polar_select](../polarization/RHPolarSelection.lean#L46). Its proof closure excludes the independence and fading predicates. The joint statement [bxq_together](BXqRank.lean) uses the previous strict span results and the new direct theorem's ingredients. [bxq_return](BXqReturn.lean) assembles all three results on the same tables, then records the proved result. [bxq_model](BXqModel.lean) supplies the closed instance.
* [Guarded compilation](../verification/bsd-column-test/build.txt) covers all new sources. The guard discarded two interrupted writes of `BXqGrid.lean` in the full run. The subsequent guarded attempt completed. A preliminary targeted build also retried `BXqJoint.lean`. [Fresh replay](../verification/bsd-column-test/replay.txt) checks module hashes, the two actual input comparisons and the empty-kernel proof. The empty kernel replayed 12,358 declarations, including 9,802 theorem statements. The general proof used 7,361 theorems without the concrete model or `Nat`. The [inventory](../verification/bsd-column-test/summary.json) pins the preceding proof closure except for its three outer wrappers. [Datum and regression checks](../verification/bsd-column-test/audit.txt) include comparisons of directions, views and selection against `4fe8bb34e`.
* All 19 package tests passed. The [review](../verification/bsd-column-test/review.txt) lists definitions, statements, innermost conjunctions and direct proof paths. The source search for explicit depth-zero statements is an index. It cannot establish that no other argument exists. [Tests](../verification/bsd-column-test/tests.txt) check the proof boundaries, the shared prime, the quantifier order and attempts to remove statement components or add premises.

Run from the root of the compact-dual checkout.

```sh
python3 -B bsd-column-test/check_column_test.py --build
python3 -B bsd-column-test/replay_checked.py
python3 -B bsd-column-test/review_column_test.py
python3 -B bsd-column-test/test_column_test.py -v
python3 -B bsd-column-test/readings.py
```

The build and replay use the shared guard. The examples supply no input to Lean.
