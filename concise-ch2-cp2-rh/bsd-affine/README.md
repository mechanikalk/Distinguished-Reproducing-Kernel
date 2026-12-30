# How the affine counts enter the totals

[The target](../bsd-general/BUClaim.lean) is still open. On every nonsingular short integral equation and at every depth $j$, does a chain of $j$ independent rational choices exist exactly when the double total $M_j(N)$ grows more slowly than $N^2$?

[The new comparison](BLMarks.lean) locates the contribution of a fixed list of rational points in the **actual total at a prime**. At almost every prime $p$ the surviving affine count completes the sum exactly. That count is at most $2p$, hence small on the required scale. What still needs control is the combined contribution from all the earlier spacings. The same exact sum holds for dependent lists of the same length.

## What determines the weights?

Use the existing [divisor scan](../bsd-order/BOScan.lean). For a signed reading $F$ with $F(1)=1$, the [earlier growth proof](../bsd-growth/README.md) writes
$$
DF(n)=\sum_{d\mid n}F(d),\qquad M_F(N)=\sum_{i=1}^N(N+1-i)F(i).
$$
A spacing $m$ reads $F(d)$ at $md$ and zero elsewhere. Call its double total $U_{F,m}(N)$. This is the same [BKStride and BKAt](../bsd-growth/BKBase.lean) as before.

The exploratory choice here is to ask when a weighted sum of these spacings gives back the input count $n$ at every positive index. This question is motivated by the prime reading $b_0(p)+(N_p-1)=p$, where $N_p$ counts the projective points. Neither a new input to the datum nor a prior rule for composite indices is needed. Write $C=W(F)$ for the weights. The last spacing reads $F(1)=1$, so the requirement determines it from shorter spacings,
$$
C(n)+\sum_{\substack{m\mid n\\m<n}} C(m)F(n/m)=n.
$$

* [BLWeight](BLWeight.lean) uses only the scan up to the predecessor. [Existence](BLSupply.lean) and [uniqueness on rows](BLData.lean) supply a signed answer at each positive index. [bl_reproduce and bl_unique](BLUnique.lean) show that it works and that every successful reading agrees with it.
* [Interchanging the two factors](BLFlip.lean) leaves the sum unchanged. Applying $W$ twice therefore recovers $F$. If $F$ is the given reading, its full sequence of double totals also determines $W(F)$ by [inversion](../bsd-order/BOBack.lean).
* [Interchanging the two indices whose product divides the endpoint](BLPass.lean) moves a divisor pass from one reading to the other. Thus $D W(DF)=W(F)$. For $b_j=D^j b_0$ and $C_j=W(b_j)$, [bl_climb](BLShift.lean) gives $D^j C_j=C_0$. [bl_forced](BLLayer.lean) proves that this determines **every** positive entry of $C_j$.

These calculations take place on the recovered rows. The formulas here use ordinary coordinates to display the comparisons.

## What one mark changes

At any prime $p$, [bl_prime](BLPrime.lean) gives $F(p)+C(p)=p$. For the [curve readings](../bsd-general/BUReading.lean) and $p\nmid h$ this says
$$
C_j(p)=N_p-1-j.
$$
Choose a fixed list of $j$ rational points with distinct first coordinates. Outside the primes dividing one positive exception count, $C_j(p)$ is exactly the number of affine cells left after deleting those marked cells. [bl_affine](BLMark.lean) uses the original [removal identity](../bsd-removal/BVLoss.lean). The exceptions affect the comparison with the list only. They leave the sequence being summed unchanged.

There is a further constraint at the square. [bl_square](BLSquareReturn.lean) reads three terms,
$$
F(p^2)+C(p)F(p)+C(p^2)=p^2.
$$
At a retained prime the first two column steps give $b_0(p^2)+p=b_0(p)^2$. [bl_grid_square](BLSquare.lean) therefore gives $C_0(p^2)=p N_p$. At **all** prime powers, including powers of omitted primes, [bl_power](BLPower.lean) gives
$$
C_{j+1}(p^{k+1})+C_j(p^k)=C_j(p^{k+1}).
$$
Thus the drop at a prime is one. At the square the drop is the old prime weight.

## Where the count occurs in the growth test

[bl_total](BLTotal.lean) interchanges the weighted scan with the two running sums. Let $J(N)$ be the double total of the indices, equal in ordinary coordinates to $N(N+1)(N+2)/6$. Then
$$
\sum_{m=1}^N C_j(m)U_{b_j,m}(N)=J(N).
$$
The first spacing contributes $M_j(N)=M_{b_j}(N)$. At $N>1$ the last spacing contributes $C_j(N)$, since it reaches its first multiple exactly once. Put
$$
S_j(N)=\sum_{1<m<N} C_j(m)U_{b_j,m}(N).
$$
Every $U$ in this middle sum is determined by totals through $\lfloor N/2\rfloor$ by [interpolation](../bsd-growth/BKInterpolate.lean). [bl_cut](BLCut.lean) separates both ends. For any independent chain, [bl_independent](BLMarks.lean) gives fixed marks such that at every surviving prime
$$
\boxed{M_j(p)+S_j(p)+\#\{\text{unmarked affine hits at }p\}=J(p).}
$$

[bl_bound](BLBound.lean) compares the two squared ordinates at the same abscissa. At most two ordinates survive at each of the $p$ abscissas, even after arbitrary deletions. So for any fixed positive magnification $k$ and $p\ge 2k$, [bl_small](BLMarks.lean) gives
$$
0\le k\,\#\{\text{unmarked affine hits at }p\}\le p^2.
$$
This controls the last term at primes. It gives no bound on $J(p)-S_j(p)$, and the growth test includes composite endpoints too.

## A finite check at 19

On $y^2=x^3+217^3$ take the [two points and tangent](../bsd-removal/README.md#a-test-at-19) used in the removal comparison. The [integer checks](readings.py) give

| Depth $j$ | $M_j(19)$ | $S_j(19)$ | $C_j(19)$ | Sum $J(19)$ | $C_j(19^2)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 25 | 1278 | 27 | 1330 | 532 |
| 1 | 196 | 1108 | 26 | 1330 | 505 |
| 2 | 540 | 765 | 25 | 1330 | 479 |

Both the independent pair and the pair consisting of the first point and its tangent output leave 25 cells at 19. At 131 the latter two marks coincide. This explains the exception count and why the existence of **some independent choice** matters. The table is a numerical check outside Lean.

## What remains to prove

[bl_compare](BLCompare.lean) gives two tests of the same $C_j$, each without access to the depth.

1. [BLRealize](BLMark.lean) asks whether there is an independent chain whose unmarked affine counts agree with the prime weights outside one finite exception. The existing removal comparison recovers its length. This is equivalent to the original independence test.
2. [BLClose](BLClose.lean) takes $W(C_j)$ and sums the weighted spacings $m\ge2$. The condition is that this sum and $J(N)$ differ by $o(N^2)$. The omitted unit spacing is precisely $M_j(N)$ by [bl_drop](BLRest.lean). This is equivalent to the original growth test.

[bl_universal](BLCompare.lean) shows that agreement of these tests on all readings returning to the initial weights is equivalent to [BUBSD](../bsd-general/BUClaim.lean). Neither implication between the two tests has been proved for all curves. The depth-zero growth assertion is still required. The [ordinary identification](../bsd-general/IDENTIFICATION.md) and the [paper's common-span argument](../../papers/bsd-compact-dual/tex/main.tex#L324) supply no premise to the Lean proof.

## Verification

From the project root run

~~~sh
python3 -B bsd-affine/check_affine.py --build
python3 -B bsd-affine/check_affine.py --replay
python3 -B bsd-affine/check_affine.py --inventory
python3 -B bsd-affine/test_affine.py -v
~~~

[bl_return](BLReturn.lean) uses the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). [bl_model](BLModel.lean) applies the same result to the existing closed example.

The [fresh replay](../verification/bsd-affine/replay.txt#L3705) compiled 838 source modules, including 29 in this package. All 67 new theorems and 18 definitions reported no axioms. The checker matched the three binder domains against the original datum and rejected a corrupted proof. The general result used 5,496 declarations including 4,391 theorems without Lean natural numbers or the field model. The full replay including the closed example checked 8,748 declarations and 6,832 theorems in an empty kernel.

The [inventory](../verification/bsd-affine/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors in the general proof. Lean still supplies types, propositions, binding, quantification over predicates, reduction and kernel checking. The saved inventory, [five evidence tests](test_affine.py), [five finite checks](readings.py) and 460 earlier regression tests passed.
