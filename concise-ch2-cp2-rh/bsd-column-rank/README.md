# Can two different depths use the same cancellation?

The [general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.
The [direct comparison](BKrDirect.lean) starts at the binders of
[polar_select](../polarization/RHPolarSelection.lean#L46). It concerns the
original signed columns. It uses no rank, marked points or fading hypothesis.

## What the joint restrictions already fix

For a fixed short equation the [same section of the two tables](../bsd-block/BBProjection.lean#L22)
gives the rational point test and the prime cells. The normalization at one
and the prime edges force the entire signed row. [Changing the presentation](../bsd-inversion/BIvJoint.lean#L24)
preserves both the point tests and the totals at equal depths. This removes
the freedom to tune a composite coefficient in order to obtain cancellation.

There is a second possible ambiguity. Even if exact totals differ, two
readings might agree to within the accuracy needed by the growth test.
Here is a way to check that possibility using the existing split of the sum.

Fix a nonsingular equation and its [coefficient](../bsd-general/BULocal.lean#L26)
$F$. Use $D$ for the divisor pass, $G_i=D^iF$ for its layers, and
$T_G(n)=\sum_{a=1}^n(n+1-a)G(a)$ for the double running total.
Use the [same exclusions and order of operations](../bsd-column-drift/README.md)
throughout. For positive $t$, write $P_t G$ for $G$ restricted to powers
$p^a$ with $a>0$ and $p\nmid t$. The two pieces are

$$
C_i(n)=T_{D(P_t G_i)}(n),\qquad
R_i(n)=T_{D((1-P_t)\,\mathrm{rough}_t G_i)}(n).
$$

Here $\mathrm{rough}_t$ keeps indices coprime to $t$.
$R_i$ includes the unit and the surviving indices with at least two distinct
prime divisors. [The exact addition](../bsd-column-drift/BCdForced.lean#L40)
gives $C_i+R_i=T_{D(\mathrm{rough}_t G_i)}$. The last divisor pass is **after**
the restriction. These sums are different from restricting the completed totals.

## Depth from a common remainder

[BKrIdentity](BKrIdentity.lean) compares **any two actual layers** $G_i,G_j$
of that equation. There is one positive exclusion $s$ for the pair. For every
positive multiple $t$ of $s$, the following are equivalent.

1. The two depths are equal, in the datum's row equality.
2. There is a fixed count $m$ such that at arbitrarily late positive $n$,
   a single remainder $r$ satisfies both inequalities
   $|C_i(n)+r|\le m n^2$ and $|C_j(n)+r|\le m n^2$.

The [test](BKrTogether.lean) even allows the remainder to change with
the endpoint. In the equal case take $r=-C_i(n)$. For unequal depths
a common remainder would put the difference within $2mn^2$.

[BKrOnly](BKrOnly.lean) imposes the further restriction $r=R_i(n)$.
A fade of $F$ at **any** depth $\ell\ge i+1$ suffices for this version
of the equivalence. [bkr_often](BKrOften.lean) supplies the small endpoints
of the original sum using the first sum of the retained magnitudes, the
recurrence inherited from the later layer, and the crossing test.
No intervening layer is assumed to fade. The forward direction of this
version needs the later fade to produce small endpoints for that particular
remainder. The uniqueness direction needs no fade.

## Why the difference is too large

Write $U(n)=T_{D\,1_{\{p\text{ prime},\ p\nmid t\}}}(n)$.
[BKrAcross](BKrAcross.lean) compares $G_i$ with the successor of any layer
obtained by continuing from $G_i$. For each such pair with later depth $j$,
there are positive $g,k,s$ such that for every positive multiple $t$ of $s$
and every endpoint $n$,

$$
U(n)\le g\big(C_j(n)-C_i(n)\big),\qquad C_j(n)-C_i(n)\le kU(n).
$$

[Growth of the unit sum](../bsd-prime-growth/BPgGrowth.lean) gives
$C_j(n)-C_i(n)\ge m n^2$ for every fixed $m$ at all sufficiently late $n$.
The threshold can depend on $m$ and $t$. Each additional pass preserves the
first lower estimate. The upper multipliers add on the common exclusion.

For one pass write $G=G_i$, $X=DG$, $j=i+1$. The lower estimate is
[the earlier column bound](../bsd-column-drift/BCdDirect.lean).
For the upper estimate, on a retained $d=p^a$ write $N$ for the original
projective grid count at $p$, and $A_d=X(2^a)$. Two is already omitted
by the mask. Choose a common multiple $l>0$ of the grid counts through
the endpoint. [The cleared count](BKrBase.lean) satisfies

$$
N V_d=l(d+G(d)+A_d).
$$

The [saving](../bsd-column-drift/BCdRule.lean) supplies $s_0$ with
$s_0|G(d)|\le(s_0-1)d$. At the first power the grid equation gives
$V_p+l\le(3s_0+1)l$. For the next power $b=pd$ the
[exact balance](BKrEdge.lean) is

$$
b+G(b)+A_b+N X(d)=p(d+G(d))+2A_b .
$$

The [matching omitted power](BKrAdvance.lean) satisfies
$2A_b\le2jA_d\le pA_d$ on the same exclusion. Hence
$V_b+lX(d)\le pV_d$. Here $X(d)=X(b)-G(b)$ has its original sign.
The endpoint weights $W_n(d)=\sum_{rd\le n,\ r\ge1}(n+1-rd)$ satisfy
$pW_n(pd)\le W_n(d)$. [Packing each power against its unique predecessor](BKrPack.lean)
cancels the auxiliary scan. Neither a weight nor a clearing is supplied to the
public theorem.

## What the marked comparison tells us

The [previous marked grid](../bsd-pole-growth/README.md) counts hits with
a pole at two in the largest certified box. Let $Z_i$ denote the column total
computed after those hits are removed at layer $i$. This choice of a subset
is exploratory. The marked reading is kept separate from the original one.
In fact [bhw_rigid](../bsd-pole-growth/BHwRigid.lean) excludes its agreement
with any actual layer when a first direction exists.

For each fixed later depth $j>i$ as in the comparison above, and the same
allowed exclusions, [bkr_rank](BKrRank.lean) and [bkr_sign](BKrSign.lean)
give the following tests without assuming fading.

* A first free direction exists exactly when $Z_i(n)>C_j(n)$ at one endpoint.
  In that case $Z_i-C_i$ eventually exceeds every fixed multiple of $C_j-C_i$.
* A first direction exists exactly when $Z_i-C_j$ eventually exceeds
  $m n^2$ for each fixed $m$. Its negation is equivalent to the opposite
  comparison with $C_j-Z_i$.

The [loss scan](BKrLoss.lean) uses the same retained terms as the signed
columns. A single strict increase forces a marked hit. Conversely one free
direction supplies arbitrarily many marked hits outside a finite exclusion.
The upper bound on $C_j-C_i$ is needed to compare that loss to actual
changes through any fixed number of passes.

[bkr_escape](BKrEscape.lean) finds arbitrarily late endpoints where the
absolute gap exceeds $m n^2$, even inside a prescribed cofinal set.
It does not decide whether a free point exists. If the first endpoint
is too close, it yields a first direction, which forces the later strict
inequalities. [bkr_mixed](BKrMixed.lean) applies this to the actual
remainder $R_j$. Given a fade at depth $\ell\ge j+1$, at arbitrarily late
endpoints $|C_j+R_j|\le n^2$ but $|Z_i+R_j|>m n^2$.

## Where the next-direction test and fading meet

The [review of the replayed declarations](../verification/bsd-column-rank/review.txt)
follows definitions inside statement types separately from proof dependencies.
It finds five innermost statements whose types reach both `BUAdvance` and
`BOThin`. The roles of the hypotheses matter here.

| Statement | What the conjunction supplies |
| --- | --- |
| [BUStep](../bsd-general/BUClaim.lean#L32) | Defines the base bound together with the equivalence at every successor. |
| [bcn_marks](../bsd-center/BCnMark.lean#L34) | Takes an advance at a possibly different depth and a list. The resulting mark uses a [fork](../bsd-slices/BSlFork.lean) whose [active slices](../bsd-slices/BSlActive.lean#L21) transfer a fade between descriptions. |
| [bcn_sample](../bsd-center/BCnSample.lean#L43) | Takes independence at the selected depth or an advance somewhere. The conclusion equates fading with the [mesh bound](../bsd-bounds/BGrMesh.lean). That bound still needs proof. |
| [bop_slice](../bsd-opposite/BOpSlice.lean#L32) | Takes an advance and produces a slice with savings. Its descent clause requires a later fade and a sign condition. |
| [bsp_span](../bsd-spacing/BSpSame.lean#L91) | Takes an advance and supplies lists inside that span. [The marked test](../bsd-spacing/BSpSame.lean#L62) asks what follows if the layer has a further fade. |

The new [joint statement](BKrReturn.lean#L27) adds a place where
`BUIndependent` and `BOFades` occur together. Its four equivalences use
independence at the unit, regardless of the depth of the signed comparison.
The last clause uses a later fade as a premise. The
[unmarked comparison](BKrIdentity.lean#L52) is independent of both tests.

## The remaining implication

The [joint return](BKrReturn.lean) identifies the depth whose signed column
can share a given cancellation. The marked comparison detects the **first**
direction at every fixed later depth. A comparison that repeats in this way
cannot by itself count successive free extensions. In [BUFree](../bsd-general/BUSpan.lean#L41)
each new point must pass the strict recovery test over the entire preceding
family. [bu_step](../bsd-general/BUClaim.lean#L37) still requires the bound
on $F$ itself and, at every $i$, both implications between smallness of
$T_{DG_i}$ and existence of such an extension at depth $i$. The pointwise
estimates here provide no cutoff for those full signed totals.

## Verification

The [finite checks](readings.py) use seven equations and two exclusions
through endpoint 1,000. They test 112,112 adjacent comparisons, including
negative increments at higher powers, and 504,504 comparisons across
distinct depths with the complement computed separately. They also compare
two marked examples at prime 9,221. No sample data enter the Lean proofs.

The [guarded build](../verification/bsd-column-rank/build.txt) checked all
28 new modules. All 46 theorems and 12 definitions reported no axioms.
The [fresh replay](../verification/bsd-column-rank/replay.txt) verified
2,518 compiled modules, checked the three input domains against
`polar_select`, and rejected a corrupted `bkr_return` proof. The general
proof has 8,974 declarations including 7,264 theorems without Lean natural
numbers or the field model. With the [closed instance](BKrModel.lean#L24)
the kernel replayed 12,226 declarations including 9,705 theorems.
The general result still uses the inherited logical primitives and Lean
kernel. The closed instance uses the concrete tower.

The [24 tests](../verification/bsd-column-rank/tests.txt) cover dependency
removal, forbidden proof dependencies, hypothesis changes, conjunctions and
examples. [33 earlier BSD tests](../verification/bsd-column-rank/previous-tests.txt)
and [the datum and thermal audits](../verification/bsd-column-rank/audit.txt)
also passed. The review records Lean's generated case splitter for
`bkr_sign` under that source theorem.

From the project root, with the checked supplier cache in place, run

~~~sh
python3 -B bsd-column-rank/check_column_rank.py --build
python3 -B bsd-column-rank/replay_checked.py
python3 -B bsd-column-rank/check_column_rank.py --inventory
python3 -B bsd-column-rank/review_column_rank.py
python3 -B bsd-column-rank/test_column_rank.py -v
python3 -B bsd-column-rank/readings.py
~~~

The [replay script](replay_checked.py) checks source, compiler, patch,
flags, imports and object hashes before starting a new proof checker.
Both Lean commands wait for the shared guard.
