# How a persistent sign affects every later divisor total

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** The most useful new conclusion is [byf_all](BYfAll.lean#L23). It relates all later scans of the very same coefficient, with a sign chosen before the later depth is known. [byf_pair](BYfPair.lean#L30) gives the consequence at one common endpoint. The [second result](#what-one-pass-forces-about-the-opposite-sign) gives a more precise comparison of two readings on one row.

## The choices in the comparison

[byf_direct](BYfDirect.lean#L46) begins with the three clauses of [polar_select](../polarization/RHPolarSelection.lean#L46). It constructs [the proof](BYfDirect.lean#L34) before recording membership. [byf_return](BYfReturn.lean#L25) combines it with the preceding proofs at the same unit and origin and on the same two faces. [byf_model](BYfModel.lean#L21) supplies a closed instance.

The choice to ask about short equations, the rational line rule and the order test belongs to the original problem. I found no proof that the two return equalities select this question. Once a whole pair $A,B$ and its nonzero [mask](../bsd-general/BUMask.lean#L18) $h$ are fixed, the comparisons here use only

$$
F=\operatorname{BUCoeff}(A,B,h),\qquad G=D^iF,\qquad H=D^jF,
\qquad (DG)(n)=\sum_{d\mid n}G(d).
$$

Write $T_G(n)=\sum_{d\le n}(n+1-d)G(d)$ and $A_G(n)=\sum_{d\le n}(n+1-d)|G(d)|$. These are the existing two scans on $G$ and its [magnitudes](../bsd-smooth/BSmSize.lean). In Lean all comparisons use recovered sums and products, with row agreement for repeated readings. No grid entries, prime marks, masks or coefficients are chosen to fit the totals.

## What the two existing proofs give together

Fix $i,G$, magnification $m$ and cutoff $b$. Call the existing [BYbSmall](../bsd-signed-growth/BYbSignStep.lean#L22) assertion $E$ for this paragraph. It asks for *one* positive $n\ge b$ with $m|T_G(n)|\le A_G(n)$.

* [byb_sign](../bsd-signed-growth/BYbSign.lean) picks $z=+m$ or $-m$ from the actual signed reading at a starting index. At each later input it gives either $zT_G(n)>A_G(n)$ or $E$.
* [byc_alternative](../bsd-layer-growth/BYcAlternative.lean#L23) can be used with an arbitrarily large requested square multiple $k$ and the **same starting index**. Either it gives $E$ or it gives a position $a$ with $|T_G(a)|>k a^2$.
* [byf_start](BYfStart.lean#L25) compares the two conclusions. The latter observation gives $A_G(a)>k a^2$. The magnitude sum cannot decrease. Hence for every $q\ge a$ the sign comparison gives $E$ or $zT_G(q)\ge k a^2$. This lower bound persists even though the signed total itself can decrease.

[byf_push](BYfPush.lean#L27) turns this fixed lower bound into one on the **moving square** after a single divisor pass. [byf_later](BYfLater.lean#L26) repeats the argument. It uses [bo_layers](../bsd-order/BORepeat.lean#L55) to identify any separately supplied derivation of a later row. The sign, original depth, mask, magnification and original cutoff stay fixed. In particular, if $E$ fails, then

$$
\exists z\in\{m,-m\}\quad\forall j>i\quad\forall k\quad
\exists d>0\quad\forall n\ge d,\qquad zT_{D^jF}(n)\ge k n^2 .
$$

The actual Lean statement keeps $E$ as a constructive alternative both when finding $d$ and when reading each $n$. This matters for [byf_sample](BYfAll.lean#L39). To obtain $E$ it suffices that, for either proposed orientation, **some** strictly later depth has arbitrarily late observations bounded above in that orientation by one fixed multiple of the square. The depth, multiple and observation points may depend on the orientation. [byf_stop](BYfLater.lean#L59) requests the next larger multiple and compares at a supplied observation.

### Why the lower bound propagates

For spacing $s$, write $n=sq+r$. [Interpolation](../bsd-growth/BKInterpStep.lean#L21) and the [exact divisor identity](../bsd-growth/BKTransfer.lean#L28) give

$$
U_s=(s-r-1)T_G(q-1)+(r+1)T_G(q),
\qquad T_{DG}(n)=\sum_{s=1}^{n}U_s .
$$

First use the persistent bound with $k=1$. [byf_early](BYfRun.lean#L53) bounds the possible opposite readings on the remaining finite prefix. Thus for a fixed $c$ each spacing costs at most $cn$ in the opposite sign, or gives $E$. For the desired multiple $k$, now request a persistent bound $2L$ starting at $a$, with $L=16(k+c)a^2$. At $n\ge2a$ take $x$ with $2ax\le n\le4ax$ by the existing rounding rule.

1. For $s\le x$ both interpolation endpoints are at least $a$. The weights sum to $s$. [byf_lower](BYfLower.lean#L33) gives $zU_s\ge2sL$. The [prefix sum](BYfHead.lean#L25) is at least $Lx^2$.
2. [byf_tail](BYfTail.lean#L25) accounts for every remaining spacing on this same scan. Their total loss is at most $cn^2$.
3. [byf_square](BYfSquare.lean#L26) gives $(k+c)n^2\le Lx^2$. Cancelling $cn^2$ proves the desired bound. At every step a witness for $E$ also finishes the argument.

## Exactly what follows at a common endpoint

Assume **only for this implication** that $F$ fades at $j$, and fix $i\le j$. [byf_small](BYfSmall.lean#L23) gives $E$ at $i$ for every $m,b$. At equal depths the older [same-row result](../bsd-layer-growth/BYcDirect.lean#L28) suffices. For a positive gap, take the square bound at $j$ on the side selected by the lower row. [byf_pair](BYfPair.lean#L30) uses the larger of the two required cutoffs. At a common positive $n\ge b$ it gives

$$
m|T_G(n)|\le A_G(n), \qquad m|T_H(n)|\le n^2.
$$

The lower endpoint can depend on $i,m,b$. The square bound at $j$ holds throughout its tail. The first inequality is an existence result for arbitrarily late endpoints. It gives neither an entire tail nor an upper bound by the square at $i$.

Here is the distinction in a finite example from the [original grid reader](../bsd-general/readings.py). Take $y^2=x^3-x+1$, $i=0$, $j=1$, $n=1000$, $m=300$. Then $T_G(n)=6656$ and $T_H(n)=-1607$.

| Quantity | Value |
| --- | ---: |
| $m\lvert T_H(n)\rvert$ | 482,100 |
| $n^2$ | 1,000,000 |
| $m\lvert T_G(n)\rvert$ | 1,996,800 |
| $A_G(n)$ | 2,254,112 |

The two conclusions at this endpoint both hold, while $m|T_G(n)|\le n^2$ fails here. This is a finite comparison. It does not test either infinite tail or supply a counterexample to BSD.

## What one pass forces about the opposite sign

Take $j=i+1$ and assume fading at $j$. Fix any $m>0$, size $c$, separation $r$ and prefix $d$. For all sufficiently late $n$, if $z=\pm m$ and $zT_G(n)>n^2$, [byf_far](BYfFar.lean#L34) supplies a positive $a$ and a doubling count $q$ with

$$
d<a,\qquad ra\le n,\qquad 2^q\le a+1,\qquad a\le 2^{q+1},
\qquad (q+2)(q+3)(-z)T_G(a)>c a^2.
$$

The earlier [power estimates](../bsd-moments/BMoFar.lean#L34) work separately for every fixed positive exponent $K$ and compare against $a^{2-1/K}$. Here the loss from the square grows only quadratically in the number of doublings. The displayed inequalities are the Lean result. Describing this loss as logarithmic in $a$ is an interpretation in ordinary coordinates.

The doubling intervals are a way of grouping the existing spacings. They introduce no observable or coefficient. For clarity, the proof uses the following finite calculation.

* Use [bds_sparse](../bsd-descent/BDsSparse.lean) with factor $c$ to obtain a fixed exclusion $t$. Its survivor count $R(x)$ satisfies $cR(x)\le x$ for $x\ge t$. Cover every integer through $t$ and through $r$ in one larger exclusion. [bds_filter](../bsd-descent/BDsFilter.lean#L40) supplies fading after this **fixed** change in the last spacing scan. The interpolation endpoints are still readings of $G$.
* Write $S(x)$ for the signed sum of the surviving nonunit spacings through $x$, with the opposite orientation. For $p=2^q$, set $l=q+2$. If $sp\le n<2sp$, the adjacent endpoints of $U_s$ both satisfy the scale bounds whenever positive. [byf_at](BYfAt.lean#L22) either finds a large reading with threshold $cpa$ or bounds the weighted spacing by $cpn$.
* [byf_scan](BYfScan.lean#L43) charges only this band. If $xp\le n$, the comparison at $2p$ pays for the entire earlier prefix. In the absence of a large reading the result is
  $$
  l(l+1)S(x)\le l n^2+cpn R(x)\le(l+1)n^2.
  $$
  For $x<t$ the signed scan is zero. [byf_band](BYfBand.lean#L31) cancels $l+1$ on signed totals. [byf_cost](BYfCost.lean#L23) descends on $n-p$ to obtain $2S(n)\le n^2$ at $p=1$.
* [byf_swing](BYfSwing.lean#L30) adds the bound from the filtered scan and restores the unit spacing by exact addition. This contradicts the large reading at $n$. [byf_finite](BYfWeight.lean#L40) bounds all allowed weights on the discarded prefix. Increasing the requested size absorbs that prefix and converts $pa$ to $a^2$ using $a\le2p$.

A consequence is [byf_down](BYfDown.lean#L22). If **one** fixed sign eventually satisfies the [weighted upper bound](BYfSide.lean#L23) for every allowed weight, fading at $i+1$ forces fading at $i$. [byf_cover](BYfCover.lean#L22) proves the weights exist and eventually exceed each requested count. No such side condition is assumed in [byf_all](BYfAll.lean#L23), [byf_small](BYfSmall.lean#L23) or [byf_pair](BYfPair.lean#L30). Its universal availability remains unproved.

## Does the existing conjunction already give the equality?

The [original reading](../bsd-general/BUReading.lean#L20) supplies a row at every depth. Its last clause says the full totals of two such rows agree exactly when the depth names agree as rows. This removes a possible choice of the total. It says nothing about which of those totals fade.

I checked the following conjunctions on the same equation.

* The [prefix proof](../bsd-grid-prefix/BYeSpan.lean#L48) recovers independence from the grid counts using the line rule. In [BUFree](../bsd-general/BUSpan.lean#L41), **every** new position over the old family must admit a further new position that cannot recover it over that family.
* [bsm_advance](../bsd-smooth/BSmAdvance.lean#L22) identifies a free enlargement by two joint scans. The scans include the path test at each prime. Its converse uses that path. The [separate growth theorem](../bsd-smooth/BSmGrowth.lean#L24) bounds the parts of the divisor total under fading. I found no derivation of the path test from those bounds.
* The [marks example](../bsd-remainders/marks/BMkReturn.lean#L21) supplies two single marks fitting the first pass, with the first dependent and the other free. This rules out deciding freedom of a **specified mark** by fit alone. It leaves the existential rank statement intact.
* The new comparisons follow the original signed sums. The [common endpoint](BYfPair.lean#L23) does not include the path condition. Requiring that condition as an input would put the missing rank implication into the test.

The [signature and dependency review](../verification/bsd-doubling-tail/review.txt) distinguishes occurrences inside definitions, hypotheses and proof bodies. Of [44 declarations with matching depth names](../verification/bsd-doubling-tail/review.txt#L17), the only literal equivalence on the original coefficient is `BUClaim` itself, a definition. A literal search can miss a composition. The [successor criterion](../bsd-general/BUClaim.lean#L32) gives a direct way to state the remaining work. Prove fading at depth zero, then prove that for every actual row $G$ at depth $i$, a free enlargement at $i$ is equivalent to fading of $DG$. Neither a transfer to an external theory nor a new choice of coefficient is needed to pose either question.

## Verification

The [guarded build](../verification/bsd-doubling-tail/build.txt) checked 33 theorems and 11 definitions in 26 new Lean files. One process stopped after writing the object for `BYfReturn`. Its output was discarded and the guarded rebuild of that file passed. The [empty-kernel replay](../verification/bsd-doubling-tail/replay.txt) verified 2,765 module objects against their source and import signatures, compared the input binders of both entry theorems with `polar_select`, replayed 12,676 declarations and rejected a deliberately corrupted proof. The model is separate from the 7,615 theorems in the general proof. The [inventory](../verification/bsd-doubling-tail/summary.json) retains the previous proof data apart from the three replaced entry and model wrappers.

The [dependency check](../verification/bsd-doubling-tail/review.txt) finds no chain or independence predicate in the proof of [byf_direct](BYfDirect.lean#L46). The proof of [byf_all](BYfAll.lean#L23) also has no fading predicate or doubling weight. Its prime estimate uses [be_column_box](../bsd-omission/BEColumnKeep.lean#L40), which reads [the original tally with an empty deletion list](../bsd-removal/BVTally.lean#L31). No proposed marked points are inputs.

The [finite checks](../verification/bsd-doubling-tail/readings.txt) compare 43,344 individual spacings against direct summation on four equations through four adjacent depth pairs. They also exercise the lower bounds on 244 positive prefixes and both outcomes of the doubling calculation. No finite example enters Lean.

[Datum lock and predecessor tests](../verification/bsd-doubling-tail/audit.txt) · [Inventory check](../verification/bsd-doubling-tail/inventory.txt) · [19 package tests](../verification/bsd-doubling-tail/tests.txt)

Run from the compact-dual checkout. The build and replay use the shared single-process guard.

```sh
python3 -B bsd-doubling-tail/check_doubling_tail.py --build
python3 -B bsd-doubling-tail/replay_checked.py
python3 -B bsd-doubling-tail/check_doubling_tail.py --inventory
python3 -B bsd-doubling-tail/review_doubling_tail.py > verification/bsd-doubling-tail/review.txt
python3 -B bsd-doubling-tail/test_doubling_tail.py -v
```
