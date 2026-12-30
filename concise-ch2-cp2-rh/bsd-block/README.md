# A cubic on the recovered plane and its prime steps

[bb_return](BBReturn.lean) uses one frame and the two selected tables for every whole pair $A,B$ and every nonzero [mask](../bsd-general/BUMask.lean). The same projection tests the rational equation and each residue cell. A rule along the prime directions then determines the original [arithmetic function](../bsd-general/BULocal.lean) at **every** positive index. This identifies two readings of the curve. The [general rank equality](../bsd-general/BUClaim.lean) still requires a comparison between independent choices and growth.

## One row, three evaluations

Let $e,f$ be the recovered frame. [bb_plane](BBImage.lean) realizes the row

$$
P=(x-1)e+yf.
$$

In these coordinates the compact label at $e$ is $r=x^3$. The compact label at $f$ is $k=(1+y)^3$. From the partner label at $f$ take the reciprocal, with zero sent to zero, to get $h'=(1-y)^3$. Equivalently [bb_reflect](BBProjection.lean) recovers the partner from the compact label on the opposite input. Thus we can use the original pair or just the compact table and the recovered operations.

[bb_image_mid](BBImage.lean) uses the [signed cubic calculation](../sight-fibres/FibreJoint.lean) to give

$$
m+m=k+h',\qquad m=1+3v,\qquad v=y^2.
$$

This includes $y=1$ at the pole. The labels determine a unique discrepancy $z$ by

$$
v+z=r+Ax+B.
$$

[bb_image](BBImage.lean) identifies it with the entire signed [BUError](../bsd-general/BUGrid.lean) for every representative of the projected row. Therefore [bb_point](BBSection.lean) reads rational points by $z=0$. [bb_hit](BBSection.lean) uses the same discrepancy at a grid cell and tests $p\mid z^2$. The comparisons are made on the recovered rows before the divisibility test. There is no division by 2 or 3 in a residue field.

The frame is fixed once. The equation selects $A,B$, and the two coordinates use a chosen translation by the unit to read the cube directly. This is an affine description with a marked frame. It makes no claim that the unmarked geometry singles out a particular equation or that all these rows lie in a metric ball.

## Extending the prime cube

The [earlier prime cube](../RHTripleReading.lean) compares different orders of three prime steps. The [fixed-column calculation](../RHPrimeOrder.lean) carries two entries along a path. The curve supplies a different displacement at each prime, so we have to specify what is carried between steps.

Let $c_p$ count the affine cells passing the projected test. The label $a_p$ satisfies $c_p+a_p=p$. [bb_label](BBSection.lean) identifies this label with the existing coefficient at each retained prime. The point at infinity is already accounted for by $N_p=c_p+1$.

Initialize $F(1)=1$. Each prime direction out of a positive index $m$ has this rule from [BBEdges](BBUnique.lean).

$$
F(pm)=
\begin{cases}
0 & p\mid h,\\
a_pF(m)-pF(m/p)&p\nmid h,\ p\mid m,\\
a_pF(m)&p\nmid h,\ p\nmid m .
\end{cases}
$$

Here $h$ is the omission mask. The predecessor $m/p$ belongs to **that same prime direction**, regardless of the order in which the other factors were encountered. [bb_projection](BBProjection.lean) supplies a simultaneous solution from the original coefficients by the [column identity](../bsd-omission/BEColumnPair.lean). [bb_unique](BBUnique.lean) compares any two such readings by descent. At $pm$ they agree at $m$ and at the earlier $m/p$ when present. A single common prime label now forces equality at $pm$. Thus the edges specify one function up to row agreement, with the same [growth test](../bsd-order/BOThin.lean) at every depth. The argument covers count primes, including those that are not norms of Gaussian primes.

For example take $y^2=x^3-x+1$. The [integer check](readings.py) gives $N_5=8$, $N_7=12$. Carrying one pair of entries through the old update with the two local displacements gives different terminal first entries.

| Order | After one step | After two steps |
| --- | --- | --- |
| 5 then 7 | $(-2,-7)$ | $(3,17)$ |
| 7 then 5 | $(-4,-11)$ | $(1,21)$ |

The prime directions give $F(35)=(-2)(-4)=8$ either way. At a repeated prime they give $F(25)=(-2)^2-5=-1$. This describes an arithmetic function on the divisibility lattice. It does not identify that lattice with the additive [Gaussian lattice](../RHLattice.lean) or the independent rational directions.

## What can the last spacing tell us about independence?

[BBLayer](BBLayer.lean) concerns every divisor depth $j$ on this very function.

There are two conclusions about the **same** last term.

* One independent choice forces that term to exceed any prescribed positive count at every index greater than one whose prime factors avoid a finite exception. The exception can depend on the count and the depth.
* At every depth that term is eventually small compared with the square of the index, even at indices containing exceptional primes. This holds for every equation under consideration. It requires no independent choice.

Thus the first conclusion cannot distinguish successive positive ranks. The second lets us remove the last term from the growth test altogether. The remaining sum still uses weights at the earlier spacings.

## Reading the sums

Write $G$ for the coefficient row after $j$ divisor passes. Write $M_G(n)$ for its double total and $W$ for [BLWeight](../bsd-affine/BLWeight.lean). In ordinary count notation the defining return for $W$ and the double total are

$$
\sum_{d\mid n}W(d)G(n/d)=n,\qquad M_G(n)=\sum_{i=1}^n(n+1-i)G(i).
$$

Sum that return twice. At $n>1$ separate the first and last spacings. The existing [cut](../bsd-affine/BLCut.lean) gives

$$
J(n)=M_G(n)+S(n)+W(n),\quad
J(n)=\sum_{i=1}^n(n+1-i)i,\quad
S(n)=\sum_{1<d<n} W(d)\sum_{1\le i\le n/d}(n+1-id)G(i).
$$

Only $i=1$ occurs at spacing $n$, and $G(1)=1$. For example at 4 the middle term is $W(2)(3+G(2))+2W(3)$. The term at 3 enters even though 3 does not divide 4.

[bb_middle](BBMiddle.lean) uses the exact cut in both directions. Apply the two available bounds at twice the requested magnification, then cancel the factor two. [bb_layer](BBLayer.lean) obtains

$$
\operatorname{BOFades}(\operatorname{BUCoeff}(A,B,h),j)
\quad\Longleftrightarrow\quad
J(n)-S(n)=o(n^2).
$$

The right side is [BBMiddle](BBMiddle.lean). Both size tests quantify over all count magnifications and all sufficiently large endpoints. The proof constructs the scans for the reverse implication. No restriction on the prime divisors of $n$ enters this equivalence.

## Why the endpoint is small

The calculation starts at depth zero. Let $N_p$ be the [original grid count](../bsd-general/BUCount.lean) including the point at infinity. At a retained prime, [bb_value](BBColumn.lean) gives

$$
W_0(1)=1,\qquad W_0(p)=N_p-1,\qquad
W_0(p^{k+1})=p^k N_p\quad(k\ge1).
$$

[bb_omitted](BBRead.lean) gives $W_0(p^k)=p^k$ at an omitted prime. Here is how the argument reads more than the value at an isolated power.

1. Omit one additional retained prime $p$. The [column calculation](../bsd-omission/BEColumn.lean) expresses this change by the two preceding spacings. [bb_move](BBMove.lean) carries it through the weighted sum. The old return gives the index itself, so [bb_kept](BBKeep.lean) can compute the changed sum at $p^k m$ with $p\nmid m$.
2. In the changed column, coefficients at multiples of $p$ vanish. [bb_lift](BBLift.lean) moves the whole power to the weight. [bb_cancel](BBFactor.lean) cancels the earlier terms in order. The coefficient of the final weight is one. This proves $W_0(p^k m)=W_0(p^k)W_0(m)$.
3. Each further pass replaces the weight by a row whose divisor sums recover the previous weight. [bb_pass](BBPass.lean) subtracts consecutive columns. The divisors left are precisely $p^{k+1}d$ for $d\mid m$. [bb_next](BBNext.lean) uses the same cancellation to preserve factorization. At pure powers the next value is the difference of consecutive old values.

The grid has at most two ordinates per abscissa. Hence $N_p\le2p+1\le3p$. [bb_initial](BBInitial.lean) gives $|W_0(d)|\le3d$ at every prime power. The difference rule [doubles the available constant](BBBound.lean) at each pass.

Fix the resulting constant $c$. For $p\ge c^2$ and a positive power $d$ of $p$, $|W(d)|^2\le c^2 d^2\le d^3$. For the smaller primes [bb_global](BBGlobal.lean) uses one common multiple of the counts through $c^2$. Removing a whole power from $n$ uses at most one copy of that prime from the common multiple. This bounds the losses independently of $n$ and the exponents. Consequently there is a count $K$ with

$$
W(n)^2\le K n^3\qquad(n\ge1).
$$

[bb_negligible](BBLayer.lean) takes the threshold $t^2 K$ at magnification $t$. Squaring and comparing counts in [bb_small](BBSquare.lean) gives $|tW(n)|\le n^2$ beyond that threshold.

## What the line rule contributes

Take a [chain](../bsd-general/BUChain.lean) of any positive length. Its last free choice admits arbitrarily many [distinct marks](../bsd-growth/BKMarks.lean) outside the preceding family. For a requested rate $r\ge1$, use $r+j$ marks. Away from one finite set of primes their cells remain distinct, $W_0(p)\ge r+j$ and $p\ge r+j$.

By the power calculation, [bb_base_rate](BBMarks.lean) extends this bound to consecutive powers. [bb_rate](BBRate.lean) loses at most one unit of the rate per pass. [bb_lower_step](BBLower.lean) strips the whole power of $p$ from the cofactor before multiplying back. It proves

$$
W(pm)\ge r W(m)
$$

whenever all prime divisors of $pm$ avoid the exception, including when $p\mid m$. The cofactor condition matters because a negative weight would reverse an inequality. [bb_growth](BBGrowth.lean) concludes, simultaneously for every such $n>1$,

$$
W(n)\ge r,\qquad M_G(n)+S(n)+r\le J(n).
$$

The growth of the **signed middle sum** is the outstanding issue. At depth zero the empty chain exists and we still need the size bound. At positive depths we still need both implications between the existence of a chain of that depth and the eventual cancellation in the middle sum. A single free choice supplies the lower bounds at every depth, so using those bounds as a count of independent choices would lose the depth information.

## Verification

Run from the project root.

~~~sh
python3 -B bsd-block/check_block.py --build
python3 -B bsd-block/check_block.py --replay
python3 -B bsd-block/check_block.py --inventory
python3 -B bsd-block/test_block.py -v
~~~

[bb_return](BBReturn.lean) takes the original input of [polar_select](../polarization/RHPolarSelection.lean#L46) and derives the conclusions before recording them. [bb_model](BBModel.lean) uses the existing closed model. [The finite checks](readings.py) exercise the formulas separately from the [proof audit](check_block.py).

The [fresh replay](../verification/bsd-block/replay.txt#L4039) compiled 917 source modules, including 26 here. The guard discarded and retried 16 inherited object files. All 64 new theorems and 21 definitions reported no axioms. The replay compared all three input domains with the locked theorem and rejected a corrupted proof of `bb_return`.

The general proof used 5,725 declarations including 4,572 theorems without Lean natural numbers or the field model. Including the closed model, the empty-kernel replay checked 8,977 declarations and 7,013 theorems. The [inventory](../verification/bsd-block/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors for the general proof. Lean still supplies types, propositions, binding, predicate quantification, reduction and kernel checking.

The [five evidence tests](test_block.py), [six finite checks](readings.py) and 491 inherited regression tests passed.
