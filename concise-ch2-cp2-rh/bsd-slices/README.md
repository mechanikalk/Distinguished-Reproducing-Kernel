# What does one part of the prime cube remember?

Fix the original coefficient $F$ of a nonsingular equation and write $G=D^iF$ for the result of $i$ divisor passes. The test on a row $X$ asks whether every fixed positive integer $k$ eventually satisfies $k|M_X(N)|\le N^2$, where

$$M_X(N)=\sum_{n=1}^N(N+1-n)X(n).$$

**Fixing any finite pattern of prime exponents with nonzero coefficient preserves the whole growth test.** This includes every subsequent number of divisor passes. The [original BSD equality](../bsd-general/BUClaim.lean) remains open. In particular, finding more prime directions gives no count of independent rational choices.

## The slice

Choose positive $d\mid t$. Keep exactly the indices $n=dm$ for which $m$ shares no prime with $t$. Thus every prime of $t$ has its exponent fixed at its exponent in $d$, possibly zero. [BSlSlice](BSlSlice.lean) reads $G(n)$ at those indices and zero at all others. It has no growth or independence premise.

Write $R_tG$ for the row retaining only indices coprime to $t$, and $S_d$ for inserting zeros so the entry at $m$ moves to $dm$. The [product rule](BSlProduct.lean) and the [value and endpoint calculations](BSlSlice.lean) give

$$
X_{d,t}=G(d) S_d R_t G,\qquad
M_{X_{d,t}}(d(n+1)-1)=dG(d)M_{R_tG}(n).
$$

The second equality reads the final endpoint before the next multiple of $d$. All the interpolation weight falls on the total through $n$. Both formulas still hold when $G(d)=0$. In that case the slice is blank.

When $G(d)\ne0$, [bsl_active](BSlActive.lean) proves for every count $j$

$$
\operatorname{BOFades}(X_{d,t},j)\ \Longleftrightarrow\
\operatorname{BOFades}(F,i+j).
$$

If the test passes at $i+1$, the [opposite-sign conclusion](../bsd-descent/BDsFar.lean) holds on every such slice. An eventual upper bound linear in $N$ on either sign of **one** of their totals then suffices for the original test at $i$. This does not supply the linear bound.

## Why the test can be recovered

* [A single difference](BSlReverse.lean) can be inverted even at two. Write $Y=X-S_pX$. For either signed multiplier $k=\pm3m$, bound the finite prefix by $C$ and the later $kM_Y(n)$ by $n^2$. Descent on $n$ gives $kM_X(n)\le(C+2n)n$. If the stride exceeded $(C+n)n$, [the interpolation inequality](../bsd-descent/BDsAt.lean) would supply a smaller $a$ with $2a\le n$ and $kM_X(a)>(C+n)a$. The inductive bound at $a$ excludes this. At $n\ge C$ the two signs give the requested bound for $m$.
* [Moving a cut through a pass](BSlLift.lean) uses $R_p D X=(1-S_p)D R_p X$. A repeated prime changes nothing. The inverse difference restores one prime at a time. [Induction on the layer](BSlLayer.lean) returns to the existing [finite omission theorem](../bsd-omission/BEFinite.lean) at the base.
* [Spacing](BSlStride.lean) reflects smallness by reading $N=d(n+1)-1$ between $n$ and $2dn$ at magnification $(2d)^2m$. [A nonzero signed coefficient](BSlScale.lean) also preserves and reflects smallness. Both operations [commute with further divisor sums](BSlCopy.lean).

The mask $t$ and pattern $d$ are fixed before applying the eventual bound. These results give no common cutoff for patterns changing with $N$.

## Extending the cube

For each retained prime $p>i^2$, take $b=p$ if $G(p)\ne0$. Otherwise take $b=p^2$. The square is forced to be negative in the latter case. Indeed $G(p)=F(p)+i=0$ implies $F(p^2)=i^2-p<0$. The change at $p^2$ on each pass equals the new reading at $p$, and all these changes are nonpositive. This [recurrence argument](BSlNonzero.lean) uses no smallness or independence hypothesis.

Given a current pattern $d\mid t$ with $G(d)\ne0$, take such a prime outside $t$. [bsl_extend](BSlControl.lean) supplies a prime outside any fixed exclusion. The [two new slices](BSlFork.lean) have patterns $d$ and $bd$ at the common mask $bt$. Their nonzero entries lie in the original slice and are [disjoint](BSlSeparate.lean) because only the second has indices divisible by $p$. Both carry every further test. They need not exhaust the parent. The same choice works simultaneously for all surviving patterns at this mask, so the construction can be repeated starting with $G(1)=1$.

If a later test passes, [bsl_red](BSlRed.lean) supplies, outside any prescribed exclusion, one prime with a negative slice in **each** layer through $i$. Its exponent may depend on the layer.

## What the rational points decide

For a selection of $i$ rational points, let $c$ count the affine cells remaining after removing their marked signs. Away from a fixed finite set of primes, $c+G(p)=p$. If $c=p$, use the square. Otherwise the prime itself works. [bsl_joint](BSlMark.lean) keeps this rule and the [rational cube](../bsd-cube/README.md) on the same grids, with one exception count. The $i$ selected points and the $2^i-1$ rational corners have different roles in the two counts.

The selection of a prime power already works for any list at distinct abscissas. On $y^2=x^3-x$, [bsl_control](BSlControl.lean) gives the marked comparison for $(0,0),(1,0)$ together with failure of freedom at the first choice. It makes no assertion that these two marks are independent or that any particular depth passes.

For a [finite numerical check](readings.py), take $i=2$ on this same equation. The two marks leave five affine cells at 5. Here $G(5)=0$, $G(25)=-2$, and $G(7)=2$. The following four slices have $t=175$ and $M_{R_tG}(4)=17$.

| Fixed factor $d$ | $G(d)$ | Endpoint $5d-1$ | Slice total |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 4 | 17 |
| 25 | −2 | 124 | −850 |
| 7 | 2 | 34 | 238 |
| 175 | −4 | 874 | −11900 |

These totals check the exact signed formula. They cannot certify an eventual inequality. The missing [two steps](../bsd-general/BUClaim.lean) are smallness of the original coefficient at depth zero and the equivalence of smallness after one more pass with a free enlargement of some chain at the current depth.

## Verification

From the parent directory run

~~~sh
python3 -B bsd-slices/check_slices.py --build
python3 -B bsd-slices/check_slices.py --replay
python3 -B bsd-slices/check_slices.py --inventory
python3 -B bsd-slices/test_slices.py -v
~~~

The [fresh replay](../verification/bsd-slices/replay.txt#L4404) rebuilt 1,004 source modules, including the 20 here. The shared guard discarded and retried 23 object writes. Lean reported no axioms for the 39 new theorems and 10 definitions. The checker matched the three input domains of [bsl_return](BSlReturn.lean#L57) to those of `polar_select` and rejected a corrupted proof.

The [saved inventory](../verification/bsd-slices/summary.json) records 5,971 declarations and 4,769 theorems for the general proof without Lean natural numbers or the concrete field model. This includes the inherited 82 host declarations, 14 project primitives and 13 generated recursors. Lean still supplies types, propositions, binding, predicate quantification, reduction and kernel checking. The [closed instance](BSlModel.lean) uses the tower in `polar_closed`. With that instance, the empty kernel replay checked 9,223 declarations including 7,210 theorems.

The [six evidence tests](test_slices.py), [seven finite checks](readings.py) and 543 inherited regression tests passed. The evidence tests reject an extra premise, missing conclusions, a removed proof step, a changed inherited declaration, and a growth or independence dependency introduced into the slice definition.
