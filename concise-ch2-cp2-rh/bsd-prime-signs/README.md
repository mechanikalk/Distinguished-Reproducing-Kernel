# What does a negative reading force on the same grid?

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The new [general theorem](BNpReturn.lean#L80) starts at the unchanged input of [polar_select](../polarization/RHPolarSelection.lean#L46). Its [conclusion](BNpReturn.lean#L24) applies to every nonsingular short integral equation and every layer of its original coefficient. The [closed instance](BNpModel.lean) witnesses the same conclusion.

## Which conjunction matters?

The [paper's rank theorem](../../papers/bsd-compact-dual/tex/main.tex#L324) starts with one span. Its [elliptic argument](../../papers/bsd-compact-dual/tex/main.tex#L614) invokes local agreement. In Lean, [two grid hits and one second difference](../bsd-grids/BGdSame.lean#L25) already fix the bounded equation and depth. The two observations on this one candidate still ask different questions.

* [BUIndependent](../bsd-general/BUChain.lean#L20) asks for a sequence. At each step [BUFree](../bsd-general/BUSpan.lean#L41) checks the family reached by the preceding steps. [BGdTest](../bsd-grids/BGdTest.lean#L23) retains this condition inside [BGdPath](../bsd-grids/BGdPath.lean#L21).
* [BOFades](../bsd-order/BOThin.lean#L20) asks for an eventual bound on the double totals of the same layer. For each magnification, one cutoff must work for every later endpoint.

The distinction is visible at a contributing prime. In the [existing example](../bsd-grids/README.md#a-numerical-check-where-the-span-matters), $y^2=x^3-x+1$ has 146 affine hits at $p=131$. The coefficient at 131 before any divisor pass is $-15$, so this prime contributes negative weight $15/131$ before any cut. At depth two the second difference is $-13$. Removing the cells for $(0,1)$ and $(1/4,7/8)$ gives exactly $144-13=131$. But the tangent at the first point contains the second. Its abscissa already belongs to the first span. This rules out **that ordered pair**. It leaves the existence of another pair open.

[One free step](../bsd-excursion/BExChecks.lean#L40) already supplies a conjunction of simultaneous numerical checks at every positive depth. The alternate [signed construction](../bsd-signal/BSgRank.lean#L22) tests the updated family via [BSgMeet](../bsd-signal/BSgMeet.lean#L22). The [bridge](../bsd-signal/BSgBridge.lean#L24) still uses the equivalence of realization and growth in its reverse proof.

## What the original signs imply

Write $G=D^iF$ for a layer of $F=\mathrm{BUCoeff}(A,B,h)$. Keep entries whose indices have no prime factor in common with a positive count $t$, setting the others to zero as in [BSpRough](../bsd-spacing/BSpRough.lean#L17). Call this row $R$. For the explanation only, divide through by the common clearing $\ell>0$. The three sums through $n$ are

$$
S=\sum_{d\le n}\frac{R(d)}d,\qquad
U=\sum_{d\le n}\frac{\max(R(d),0)}d,\qquad
V=\sum_{\substack{d\le n\\ d=p^r,\ r>0}}\frac{\max(-R(d),0)}d.
$$

Here $p$ ranges over primes. Lean uses cleared counts. The [positive part](BNpParts.lean#L37) pads indices outside the divisors of $\ell$ by zero. All indices through $n$ divide $\ell$. The [power restriction](BNpPowerRows.lean#L17) tests the original index. Both readings are single valued up to row agreement. The given layer determines every summand.

[The finite comparison](BNpBalance.lean#L24) gives $1\le U$ and $U-S\le UV$ **without a growth assumption**.

1. For each $R(a)<0$, [bnp_exact](BNpPower.lean#L78) finds a full prime power $d$ and a cofactor $m$ with $dm=a$, $R(d)<0$, $R(m)\ge0$ and $R(d)R(m)=R(a)$.
2. [bnp_pair](BNpHit.lean#L23) proves the exact cleared identity. The pair contributes $\ell^2(-R(a))/a$ to the product of the two nonnegative readings. The product $dm$ fixes the original index. The proof needs one such pair at each negative index, even when several would work.
3. [bnp_scan](BNpScan.lean#L21) sums in the original order. [bnp_box](BNpBox.lean#L107) bounds the divisor scan by the product of the two full sums. The unit at 1 supplies the lower bound for $U$.

Thus $2S<1$ forces $2V\ge1$ by [bnp_half](BNpBalance.lean#L53). If a **strictly later** layer $k=i+j$ fades, [bsp_low](../bsd-spacing/BSpBelow.lean#L56) supplies the required low prefix after every finite cut. [bnp_tail](BNpTail.lean#L24) additionally removes all primes through an arbitrary starting index. [bnp_interval](BNpBlock.lean#L78) transports the resulting half-unit block to the original cut for every clearing. Iterating gives [BAUnbounded](../bsd-tail/BAStack.lean#L21) on prime powers alone. A prime power and its prime need separate checks.

For instance, on the same $y^2=x^3-x+1$ at depth zero, the first seven entries are $1,0,0,0,-2,0,-4$. They give $S=1/35$, $U=1$ and $V=34/35$. At 55 the split is $(-2)\cdot 2=-4$, with the negative sign from 5 and the positive cofactor from 11. At 121 the value is $-7$ even though the value at 11 is $+2$. [These finite checks](test_readings.py) explain why the theorem keeps the exponent.

## Which grids can test the selection?

Under that same later growth hypothesis, [bnp_link](BNpLink.lean#L22) proves an equivalence for **fixed** $C$ and $F'$ at depth $k$. They are the span and marks of an ordered selection exactly when, outside one finite cut, every negative prime-power contribution at depth $i$ supplies a grid passing the joint checks for those same $C,F'$. The prime has a negative power at every depth up to $i$, possibly at different exponents. That grid pins the equation, reads the [original later column](../bsd-spacing/BSpMarked.lean) and tests the marks against the original double totals at $k$. The pins and grid use one and the same frame in this check. The preceding grid theorem is also returned as its own existential statement. The cut may depend on the proposed selection. It never changes the later totals. [bnp_live](BNpLive.lean#L20) prevents vacuity in the reverse proof.

[bsp_marked](../bsd-spacing/BSpMarked.lean#L28) already gives the column for a list of distinct abscissas. In the reverse direction of [bnp_link](BNpLink.lean#L22), only the column's exclusion of masked primes and the full grid test are used after finding one negative reading. The remaining existential step matters. From growth alone we still need to **produce** a valid ordered selection. Conversely a selection must force the eventual bound. At depth zero the empty selection is immediate and [the bound is still required](../bsd-general/BUClaim.lean#L32). No strictly earlier layer exists for this case.

### Check at depth zero

[bu_begin](../bsd-general/BUChain.lean#L34) supplies the empty chain. [bcr_zero](../bsd-crossing/BCrUniform.lean#L30) makes the remaining assertion exactly $\mathrm{BOThin}(F)$. [bcv_first](../bsd-collisions/BCvFirst.lean#L69) gives the eventual square bound on the **first** sum at every depth. The question concerns the **second** sum $T(n)=\sum_{d=1}^n(n+1-d)F(d)$. By [BWnResult](../bsd-windows/BWnReturn.lean#L26) it suffices to prove

$
\forall m>0\quad \exists b\quad \forall r\ge b,\ r>0\qquad m\,|T(r^2)|\le r^4 .
$

The estimate on changes between nearby endpoints allows this reduction to squares. It leaves the magnitudes at those squares to be proved. The long intervals in the same result are conditional on fading at a layer and have no uniform bound on the gaps.

## Verification

Run from the compact-dual project root. The build and replay use the shared guard. The other checks read saved evidence or finite examples.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-prime-signs/check_signs.py --build
python3 -B bsd-prime-signs/check_signs.py --replay
python3 -B bsd-prime-signs/check_signs.py --inventory
python3 -B bsd-prime-signs/test_signs.py -v
python3 -B bsd-prime-signs/test_readings.py -v
python3 -B bsd-prime-signs/review_signs.py
```

[The reading index](review_signs.py) follows theorem types and definitions. In the preceding grid kernel, 43 definitions and 68 theorem types reach both a rank test and a growth test. The new kernel has 44 and 69, respectively. All ten direct theorem-type mentions of `BUBSD` and all eight of `BUClaim` put it on the left of an equivalence. Use the index to locate statements for manual inspection. A name search cannot decide provability.

The [fresh replay](../verification/bsd-prime-signs/replay.txt#L6110) rebuilt 1,518 sources. A [guard stop](../verification/bsd-prime-signs/replay.txt#L5182) caused the checker to discard the first output for the inherited `BExForce.lean` and repeat it under the same guard. All 39 local declarations reported no axioms. The empty kernel accepted 10,285 declarations, checked the three original binder domains and rejected a corrupted copy of `bnp_return`.

The [general proof inventory](../verification/bsd-prime-signs/summary.json) counts 7,033 declarations including 5,629 theorems without Lean natural numbers or the field model. The 82 inherited host declarations, 14 project primitives and 13 generated recursors remain in scope. The closed instance uses the earlier concrete model separately.

All eight evidence checks passed, including the saved inventory comparison, input lock and removal of required dependencies. The seven datum tests, 134 thermal tests and seven finite examples across this package and the preceding grid package passed. The three locked sources were also byte-identical to the reference commit `4fe8bb34e`.
