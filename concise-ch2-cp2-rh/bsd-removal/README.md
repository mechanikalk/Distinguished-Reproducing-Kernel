# Which rational points survive the count?

Fix one short integral equation $y^2=x^3+Ax+B$ and mark a finite set of rational points with distinct first coordinates. Keep the same points as the prime varies. The [comparison](BVCompare.lean) asks what we can recover in two ways.

| Observation | Exact condition for agreement of two sets of marks |
| --- | --- |
| [Which cells are marked](BVSight.lean) at all primes outside one finite exception | The rational point sets agree, including the signs of the ordinates. |
| [Every coefficient, or every double total](BVCompare.lean) of the divisor readings that match the removals on the same nonsingular equation | The sets have the same size. |

The second observation measures the number of marks even when they are dependent. It gives a precise way to state the remaining [BSD question](BVRealize.lean) on a single sequence. **Does its double running sum grow more slowly than the square of the endpoint exactly when some independent set of rational points produces its prime readings?** The reduction to that question is proved. The answer for all curves is open.

## One grid, two observations

[The original datum](../polarization/RHPolarSelection.lean#L46) supplies the unit and the rows. We keep the equation, [prime grid](../bsd-local/BQCell.lean), [point test](../bsd-general/BULine.lean) and [coefficient readings](../bsd-general/BUReading.lean) of the earlier work. The [paper](https://zenodo.org/records/20807682) suggests asking which multiplicity follows from common local observations. The [complexity work](../bsd/README.md#what-survives-a-repeated-reading) motivates testing exactly which distinctions survive a repeated reading.

1. [BVAt](BVBase.lean) compares a rational coordinate $x$ to a grid coordinate $a$ by clearing $x-a$ to a whole multiple of $p$ with a denominator missed by $p$. [Existence](BVReduce.lean) uses the count inverse. [Uniqueness](BVUnique.lean) uses the squared difference and the bound on grid coordinates.
2. [bv_seen](BVHit.lean) places a fixed rational point in a cell counted on the original equation whenever the prime misses the chosen denominators. If two points differ, [bv_pair](BVSight.lean) separates the cells using the squared numerator of a differing coordinate.
3. [BVOutside](BVOutside.lean) means that a single positive count $m$ works for every prime $p\nmid m$. Multiply the exception counts to combine tests. [bv_witness](BVOutside.lean) uses the [earlier prime supply](../bsd-rotation/BTSupply.lean) to find a surviving prime. Thus a point absent from a proposed list can be seen at a prime where it misses *all* its marks. This proves [bv_sight](BVSight.lean) without assuming a matching between the lists. The result recovers membership up to row agreement. It gives no ordering of the marks.

## Why the depth is forced

For $s$ marks let $N_p$ be the original projective count and $R_p$ the count after removing the marked cells. Infinity stays. [bv_loss](BVLoss.lean) proves $R_p+s=N_p$ outside a single exception count. Each step removes one hit in the actual count scan. Distinct first coordinates prevent a collision outside the exceptions.

For the rest of the comparison take $h=6(4A^3+27B^2)^2\ne0$. A [divisor pass](../bsd-order/BOScan.lean) takes $b_j$ to $b_{j+1}(n)=\sum_{d\mid n}b_j(d)$, starting with the earlier coefficients $b_0$. The [prime identity](../bsd-general/BUReading.lean) gives $N_p+b_j(p)=1+p+j$ whenever $p\nmid h$.

[BVFit](BVFit.lean) simply asks whether $R_p+G(p)=1+p$ outside one exception count. Its definition has no $s$, $j$, independence test or growth condition. For $G=b_j$ the two identities above give
$$
R_p+b_j(p)+s=1+p+j.
$$
At one common surviving prime, cancellation forces $s=j$ if the fit holds. Conversely $s=j$ gives the fit at **every** common surviving prime. [bv_fit](BVFit.lean) proves both directions. The exceptional primes for the marks affect only this comparison. They never change $b_j$.

Every list has a fitting divisor reading. For a fixed curve and mask, [bv_totals](BVCompare.lean) shows that two such readings agree at every positive index exactly when the numbers of marks agree. The same holds after summing twice by [the earlier inversion proof](../bsd-order/BOBack.lean). In particular, equal sizes give the same outcome on the growth test. We have restricted this assertion to the original divisor readings. Prime values alone would leave an arbitrary sequence undetermined at composite indices.

## A test at 19

On $y^2=x^3+217^3$ take $P=(-42,3185)$, $Q=(1302,47089)$ and the third intersection $T$ of the tangent at $P$. In ordinary coordinates [the first two are independent](../bsd-directions/ORDER.md#count-the-distance-classes), while the line rule already gives $T$ from $P$. The [finite checks](readings.py) number cells by $1+x+19y$ for the two least nonnegative residues. At 19 the grid has 27 hits plus infinity.

| Points | Cells at 19 | Remaining projective count | Matching prime reading |
| --- | --- | ---: | ---: |
| $P,Q$ | 244, 144 | 26 | $-6$ |
| $-P,Q$ | 149, 144 | 26 | $-6$ |
| $P,T$ | 244, 127 | 26 | $-6$ |

At 131 the reductions of $P,T$ coincide. The denominators of $T$ exclude 5 and 13. None of these primes divides the curve mask. This is why the exception count may depend on the marks.

At higher powers [bv_power](BVPower.lean) proves, including at omitted primes,
$$
b_{j+1}(p^{k+1})=b_{j+1}(p^k)+b_j(p^{k+1}).
$$
The proper divisors of $p^{k+1}$ give exactly the earlier scan at $p^k$. In ordinary series notation this multiplies the local series by $1/(1-T)$ at each pass. For instance $b_2(19^2)=32$, whereas substituting the modified prime value into the original elliptic recurrence gives $(-6)^2-19=17$. The finite examples are separate from the Lean proofs.

## Where independence enters

[The internal example](BVOrigin.lean) takes $B=0$ and any nonzero signed $A$, including $A=1$. The singleton $(0,0)$ fits precisely one pass. Its line closure cannot supply an independent step. The proof rules out an independent choice **with exactly this mark**. It leaves the existence of other choices on that equation open.

[BVPick](BVPick.lean) keeps one ordinate for each step of the [line closure test](../bsd-general/BUInterval.lean). We can add the marks to every such chain and forget them again. [BVRealize](BVRealize.lean) asks for some independent selection that fits $G$, leaving its length unspecified. For every $G$ obtained at depth $j$, [bv_realize](BVRealize.lean) proves
$$
\mathrm{BVRealize}(G)\ \Longleftrightarrow\ \mathrm{BUIndependent}(j).
$$
The converse from a fit recovers the missing length by cancellation. The separate [size test](../bsd-order/BOThin.lean) is
$$
\sum_{n=1}^{N}(N+1-n)G(n)=o(N^2).
$$
[The universal reduction](BVRemoval.lean) proves the equivalence of [BUBSD](../bsd-general/BUClaim.lean) with agreement of these two tests on every divisor reading for every nonsingular short integral equation. Neither implication between realizability and smallness is assumed. Both remain to be proved in general. The [identification of rank and central order](../bsd-general/IDENTIFICATION.md) uses ordinary mathematics outside Lean. The refined leading coefficient formula is outside this rank question.

## Verification

[bv_return](BVReturn.lean) uses the original input and records the conclusion only after deriving it. [bv_model](BVModel.lean) instantiates that theorem. Considering the short equation, deleting one sign per marked abscissa, and asking the size question are exploratory choices. The proofs establish their consequences without a claim that these are the only possible observations.

From the project root run

~~~sh
python3 -B bsd-removal/check_removal.py --build
python3 -B bsd-removal/check_removal.py --replay
python3 -B bsd-removal/check_removal.py --inventory
python3 -B bsd-removal/test_removal.py -v
~~~

The [fresh replay](../verification/bsd-removal/replay.txt#L3465) compiled 787 source modules, including the 22 here. The 58 new theorems and 22 definitions all reported no axioms. The checker compared the three binder domains against [polar_select](../polarization/RHPolarSelection.lean#L46) and rejected a corrupted proof of the public theorem. The general proof replayed 5,349 declarations including 4,277 theorems without Lean natural numbers or the field model. The empty kernel replay with the closed instance checked 8,601 declarations including 6,718 theorems.

The [inventory](../verification/bsd-removal/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors in the general proof. Lean still supplies types, propositions, binding, quantification over predicates, reduction and kernel checking. The closed example uses the inherited tower indexed by Lean natural numbers. The saved inventory check, [five tests of the evidence](test_removal.py), [four finite checks](readings.py) and 442 preceding regression tests passed.
