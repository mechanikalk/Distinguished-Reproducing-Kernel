# Which omitted primes can affect the growth test?

**No finite set of additional prime omissions changes the answer at any depth.** This holds for the original [BOFades](../bsd-order/BOThin.lean) on every nonsingular short integral equation. The comparison uses the double totals themselves. It requires no convergence theorem for an external series.

This matters because two fixed rational marks can occupy the same cell at some primes. [The earlier removal proof](../bsd-removal/README.md) excludes those primes when comparing the marks. We can now delete all those primes from the **coefficients used in the growth test**, with the same decision at every depth. [The equality with independence](../bsd-general/BUClaim.lean) remains open.

## One omission affects infinitely many inputs

Use the original curve $y^2=x^3+Ax+B$ and [mask](../bsd-general/BUMask.lean) $h=6(4A^3+27B^2)^2\ne0$. The following expressions describe the recovered count operations in ordinary coordinates. For a positive multiplier $t$, let $b^{(th)}_0$ be [BUCoeff](../bsd-general/BULocal.lean) evaluated with the extra omissions in $th$. The superscript records the input to the coefficient rule. The original mask of the curve stays fixed. Write

$$
b^{(h)}_{j+1}(n)=\sum_{d\mid n}b^{(h)}_j(d),\qquad
M_F(N)=\sum_{i=1}^{N}(N+1-i)F(i).
$$

[be_omit](BEPrime.lean) proves for every actual reading $G=b^{(th)}_j$ that
$$
\mathrm{BOFades}(b^{(h)}_0,j)\quad\Longleftrightarrow\quad M_G(N)=o(N^2).
$$

The multiplier may depend on the chosen marks. It is fixed before testing all large endpoints. A zero multiplier or an omission list growing with the endpoint is outside the result.

For example, on $y^2=x^3+217^3$ the trace at 19 is $-8$. A [finite check](readings.py) gives these depth-zero totals.

| Endpoint | Original | After omitting 19 |
| --- | ---: | ---: |
| 19 | 25 | 33 |
| 25 | −10 | 46 |

The sign at 25 changes. Even arbitrarily far out, the coefficient rule has changed at multiples of 19. Controlling a finite prefix of the totals would not justify the comparison.

## What the two column steps force

Use the [existing spacing](../bsd-growth/BKBase.lean) $S_p F$, which reads $F(i)$ at $pi$ and zero elsewhere. For a retained prime $p$ and the original trace $a=p+1-N_p$, the first two [column updates](BEColumnPair.lean) give the exact relation

$$
G=F-a\,S_p F+p\,S_p^2 F.
$$

Here $F=b^{(h)}_j$ and $G=b^{(ph)}_j$. At depth zero [be_column](BEColumn.lean) separates inputs missed by $p$, inputs divisible just once and inputs divisible at least twice. At the last kind of input the three terms cancel by the original recurrence, including when an earlier reading vanishes. The [grid bound](../bsd-affine/BLBound.lean) gives $|a|\le p$. [be_pass](BEScan.lean) moves the same equation through each divisor pass by [interchanging its two scans](BEScanStride.lean). [be_total](BEScan.lean) applies it to the actual double totals at every endpoint.

Write $U_{F,p}(N)=M_{S_pF}(N)$. The [earlier interpolation](../bsd-growth/BKInterpolate.lean) expresses this through the two totals at $q=\lfloor N/p\rfloor$ and $i=\max(q-1,0)$, with nonnegative weights adding to $p$. Both $pi$ and $pq$ are at most $N$. Thus [be_stride](BEStretch.lean) gives

$$
k|M_F(i)|\le r i^2,\quad k|M_F(q)|\le r q^2
\quad\Longrightarrow\quad pk|U_{F,p}(N)|\le rN^2.
$$

If the input estimates begin at threshold $B$, [be_later](BEAfter.lean) uses $p(B+2)$ as a sufficient threshold. Consequently [be_forward](BEForward.lean) transfers smallness from $F$ to $G$.

## Why restoring the prime works

Applying absolute values immediately would give a cost $(|a|+1)/p$, which can reach or exceed one under the available bound. Instead apply the same equation a second time with opposite trace, forming $H=G+aS_p G+pS_p^2 G$. This second signed reading is an auxiliary calculation on the same rows. Its [existence](BESquareSupply.lean) follows from the original sums and products. No other curve is assumed.

The two odd offsets [cancel exactly](BESquareEq.lean). With $m=p^2$ and $c=a^2-2p$ the result is

$$
H=F-cS_m F+m S_m^2 F,\qquad |c|\le m-2.
$$

[be_trace](BETrace.lean) gets the last inequality from $0\le a^2\le p^2$ and $2\le 2p\le p^2-2$ for $p\ge3$. The original mask already contains two. If $G$ is small, the forward comparison makes $H$ small also.

For fixed $k>0$, take an endpoint beyond the threshold where $mk|M_H(N)|\le N^2$. If $k|M_F(i)|\le r i^2$ at the earlier endpoints used by the two spacings, [be_tight](BECost.lean) gives

$$
mk|M_F(N)|\le\bigl(1+(m-1)r\bigr)N^2.
$$

1. [be_prefix and be_start](BEStart.lean) obtain an initial integral $r\ge m$ from the finite prefix. The right hand side is at most $mrN^2$. Since the [needed endpoints](BEShort.lean) are strictly earlier, induction extends the estimate to every endpoint.
2. When $r=s+1$ with $s\ge m$, the sharper inequality $1+(m-1)(s+1)\le ms$ lowers the eventual bound to $s$. The threshold may increase at each step. [be_improve](BEReverse.lean) accounts for both earlier spacings.
3. [be_reverse](BEReverse.lean) repeats this finite descent until the bound is $m$. Starting with $k$ equal to $m$ times the desired magnification then gives the original square test. There is no assumed growth bound on $F$.

[be_invert](BEInvert.lean) combines the two directions. [be_one](BEPrime.lean) supplies the trace and its bound at the actual prime. [be_finite](BEFinite.lean) removes one prime at a time from any positive multiplier. A prime already omitted leaves the prime support unchanged, so it never incurs a second column correction.

## What remains visible

* **Two curves.** [be_outside](BEOutside.lean), applied with the two proved single-prime laws in [be_curve](BETheory.lean), shows that agreement of projective counts outside a finite exception implies identical growth decisions at every depth. Both masks can be enlarged to one common product before comparing coefficients.
* **One list.** [be_clean](BEFit.lean) finds a single multiplier for the fixed rational list, before the depth is chosen. At every retained prime the remaining projective count $R_p$ satisfies $R_p+b^{(th)}_j(p)=1+p$ exactly when the list has length $j$. All the enlarged readings still have the growth decisions of the original ones.
* **An independent list.** [be_witness](BECompare.lean) shows that independence at depth $j$ is equivalent to existence of a finite omission and an independent list fitting every retained prime of that reading. The length follows from the fit. [be_length](BEFit.lean) finds a common surviving prime even when the multiplier is chosen after the list.

[be_universal](BECompare.lean) keeps both missing implications explicit. Every independent fit must force smallness of the very reading it fits. Conversely, smallness must supply some independent fit after finite omissions. Even the empty list at depth zero requires a proof of smallness. Removing finite exceptions cannot turn a dependent choice into an independent one. The [ordinary identification](../bsd-general/IDENTIFICATION.md) and [the paper](../../papers/bsd-compact-dual/tex/main.tex#L324) supply no assumptions here.

## Verification

Run from the project root.

~~~sh
python3 -B bsd-omission/check_omission.py --build
python3 -B bsd-omission/check_omission.py --replay
python3 -B bsd-omission/check_omission.py --inventory
python3 -B bsd-omission/test_omission.py -v
~~~

[be_return](BEReturn.lean) starts with the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). It derives the result before recording it. [be_model](BEModel.lean) instantiates that theorem with the earlier closed example.

The [fresh replay](../verification/bsd-omission/replay.txt#L3803) compiled 870 source modules, including 32 in this package. All 82 new theorems and 14 definitions reported no axioms. The checker compared the three binder domains with the locked datum and rejected a corrupted proof. The general result used 5,590 declarations including 4,471 theorems without Lean natural numbers or the field model. The full replay including the closed example checked 8,842 declarations and 6,912 theorems in an empty kernel.

The [inventory](../verification/bsd-omission/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors in the general proof. Lean still supplies types, propositions, binding, quantification over predicates, reduction and kernel checking. The [five evidence tests](test_omission.py), [six finite checks](readings.py) and 470 earlier regression tests passed.
