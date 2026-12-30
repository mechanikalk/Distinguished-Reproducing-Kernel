# What forces cancellation after one more divisor pass?

The goal is the unchanged [BUBSD](../bsd-general/BUClaim.lean). At every count $j$ on the same nonsingular short integral equation, does the existence of $j$ independent choices agree with smallness of the double running sums after $j$ divisor passes?

[The joint result](BKJoint.lean) gives constraints on each side. **A further independent choice** gives arbitrarily many marks inside a *single* smaller closed family. **A further small pass** forces a negative total at the previous depth and a quantitative cancellation at every sufficiently large even endpoint. The implication from either side to the other remains open.

## What one free choice forces

Start with a family $C$ already reached by the [line rule](../bsd-general/BULine.lean) and a rational position $x$. Write $C[x]$ for the positions forced by adjoining $x$. As before, an affine position remembers both signs of the ordinate.

[bk_room](BKRoom.lean) proves that the original independence test is equivalent to these requirements.

* The new position $x$ lies outside $C$.
* For each $y$ in $C[x]$ outside $C$, there is one closed family $H$ between $C$ and $C[y]$ which misses $y$. In $H$ outside $C$ we can mark arbitrarily many rational points with distinct first coordinates.

The order of the quantifiers matters. Choose $H$ before the number of marks. To prove this, take a strict drop from $y$ to $z$ and use $H=C[z]$. Another drop is still available at every stage by [bu_replace](../bsd-general/BUSpan.lean). [bk_supply](BKMarks.lean) first makes the shorter list in a smaller span and then marks a point that span cannot recover. In the reverse direction even one mark in $H$ supplies the required strict drop.

For a divisor reading $G=b_j$, [bk_margin](BKMarks.lean) now gives
$$
\forall k,\quad b_j(p)+k\le p
\quad\text{for every prime outside a finite exception set depending on the choices and }k.
$$
Mark $j+k$ points inside one adjoining. [The removal identity](../bsd-removal/BVLoss.lean) and the [prime identity](../bsd-general/BUReading.lean) give precisely the remaining affine count as the gap. The same argument works at any fixed reading depth. This bounds the prime terms of the totals and cannot by itself single out a last small depth.

## Read a divisor pass using the previous totals

The following calculation uses the existing [scan](../bsd-order/BOScan.lean) on whole rows. It applies to every such reading $F$ with $F(1)=1$. Write
$$
D F(n)=\sum_{i\mid n}F(i),\qquad
M_F(N)=\sum_{i=1}^N(N+1-i)F(i).
$$
For each spacing $m$ put the old readings at $m,2m,3m,\ldots$ with blank entries elsewhere. Let $U_m(N)$ be their double total. These are [BKStride and BKAt](BKBase.lean).

For $N=mq+r$ with $0\le r<m$, [bk_interpolate](BKInterpolate.lean) gives the exact formula
$$
U_m(N)=(m-r-1)M_F(\max(q-1,0))+(r+1)M_F(q).
$$
As the endpoint increases, one unit of weight moves to the right until the next multiple is reached. At that multiple the pair of endpoints advances. Both weights are counts. At $N=0$ both totals are zero.

[Scan interchange](BKSwap.lean) applied to the pairs $im=n$ gives [the divisor sum](BKDiv.lean) in either order. Applying the same comparison to the two running sums yields [bk_transfer](BKTransfer.lean),
$$
M_{DF}(N)=\sum_{m=1}^{N}U_m(N).
$$
These proofs use the equality of the actual rows on both traversals. They require no limiting argument. In particular [bk_pass](BKSign.lean) propagates nonnegativity of **all** totals through a fixed endpoint to the next pass. If a negative total occurs after any number of passes, [bk_earlier](BKSign.lean) recovers a negative total of the original input no later than that endpoint.

## The compulsory contribution

Write $N=a+d$ with $a\ge d$. Every spacing $a<m\le N$ reaches exactly one multiple. Its contribution is $N-m+1$ because the reading at the unit is one. This gives [bk_split](BKTail.lean),
$$
M_{DF}(N)=\sum_{m=1}^{a}U_m(N)+\frac{d(d+1)}2.
$$
The proof doubles the tail and obtains the product $d(d+1)$ directly. With $a=\lceil N/2\rceil$ and $d=\lfloor N/2\rfloor$, [bk_balance](BKBalance.lean) proves that passing the original size test at the next depth is equivalent to the first sum cancelling the triangular contribution to within every fixed fraction of $N^2$, eventually. Both odd and even endpoints enter this equivalence.

At $N=2d$, write $H_d=\sum_{m=1}^{d}U_m(2d)$. Already the single magnification sixteen gives
$$
16|M_{DF}(2d)|\le(2d)^2
\quad\Longrightarrow\quad
-16 H_d\ge (2d)^2+8d > (2d)^2\qquad (d>0).
$$
[bk_force](BKForce.lean) exposes the strict inequality. [bk_cancel](BKCancel.lean) supplies a threshold beyond which it always holds if the next pass is small. If the previous totals had all been nonnegative, every term of $H_d$ would be nonnegative. [bk_sign](BKCancel.lean) uses finite search to give a positive index witnessing strict negativity. In particular, if every total at one layer is nonnegative, **no later divisor pass can be small** by [bk_growth](BKGrowth.lean).

## Why the strict inequality is insufficient

[Finite checks](readings.py) compare the first two layers on $y^2=x^3+B$. At $N=1000$ the compulsory contribution is $125250$.

| $B$ | First negative $M_0$ | First negative $M_1$ through 1000 | $H_{500}$ | $M_1(1000)$ |
| --- | ---: | ---: | ---: | ---: |
| $1$ | 9 | none | 221696 | 346946 |
| $8$ | 9 | 51 | −138472 | −13222 |
| $217^3$ | 25 | 288 | −451070 | −325820 |

For an elementary control take $F(1)=1$, $F(2)=-c$, and zero elsewhere. At each even endpoint direct summation gives $M_{DF}(2d)=(2-c)d^2+d$. For $c=3$ the negative first sum exceeds the required magnitude at every positive $d$, yet the total stays of quadratic size. For $c=2$ the divisor reading alternates $1,-1$ and the double totals grow only linearly. These control sequences test the scan argument. Neither comes from the coefficient construction, which omits two. This calculation and the finite table are outside the Lean proofs.

## Remaining equality

[bk_universal](BKJoint.lean) proves the equivalence of the original question with the following two obligations, for every allowed curve and mask.

1. Prove smallness at depth zero.
2. At each depth show that the availability of an adjoining with the closed families above is equivalent to the full cancellation test on the previous totals.

The first condition is still required. The second needs a relation between the **same** curve's line closure and the signed contribution of the shorter spacings. The sign restriction, the bound at primes and a numerical fit at one endpoint do not supply it. [The ordinary identification](../bsd-general/IDENTIFICATION.md) is separate from these internal claims.

## Verification

From the project root run

~~~sh
python3 -B bsd-growth/check_growth.py --build
python3 -B bsd-growth/check_growth.py --replay
python3 -B bsd-growth/check_growth.py --inventory
python3 -B bsd-growth/test_growth.py -v
~~~

[The return theorem](BKReturn.lean) starts with the original three domains of [polar_select](../polarization/RHPolarSelection.lean#L46). The same representatives support the earlier removal result and the new comparisons. [The closed example](BKModel.lean) uses the original field witness. The spacing, the cut at half and the magnification sixteen are devices used in the proof. No new observation or assumption is required at the input.

The [fresh replay](../verification/bsd-growth/replay.txt#L3566) compiled 809 source modules, including the 22 here. The 51 new theorems and 15 definitions all reported no axioms. The checker matched the three binder domains and rejected a corrupted proof. The general proof used 5,413 declarations including 4,326 theorems without Lean natural numbers or the field model. The empty kernel replay including the closed witness checked 8,665 declarations and 6,767 theorems.

The [inventory](../verification/bsd-growth/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors in the general proof. Lean still supplies types, propositions, binding, quantification over predicates, reduction and kernel checking. The closed model uses the inherited tower indexed by Lean natural numbers. The inventory check, [five evidence tests](test_growth.py), [four finite checks](readings.py) and 451 preceding regression tests passed.
