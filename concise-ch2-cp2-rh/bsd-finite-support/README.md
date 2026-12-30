# What does the same cubic force?

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** [bfs_return](BFsReturn.lean#L94) starts with the original [polar_select](../polarization/RHPolarSelection.lean#L46) binders. Its [conclusion](BFsReturn.lean#L25) proves a restriction on the two readings of the same equation at every depth. The [closed instance](BFsModel.lean#L21) uses the existing model.

## Where a choice enters

The common measurement is [BUError](../bsd-general/BUGrid.lean#L18), the difference $x^3+Ax+B-y^2$. In the kernel inventory, this is the only definition in the `RH` namespace reached from both `BUIndependent` and the pair `BUCoeff`, `BOFades` by expanding definitions. They also use the same earlier arithmetic and relation.

* [BUPoint](../bsd-general/BULine.lean#L19) tests zero for a fixed rational pair. [bu_detect](../bsd-general/BUDetect.lean#L21) proves an exact identification here. Testing that **same pair** on every retained prime with a nontrivial cubic return is equivalent to the point test.
* [BUHit](../bsd-general/BUGrid.lean#L24) tests individual grid cells. [BUCount](../bsd-general/BUCount.lean#L17) records how many pass plus one for infinity. A count supplies no particular pair common to all primes.
* [BUFree](../bsd-general/BUSpan.lean#L41) examines each new position relative to the span **already reached**. [BOThin](../bsd-order/BOThin.lean#L20) tests the size of double totals at **every later endpoint** for each magnification.

Choosing the cubic family, line closure and growth test is part of asking this question. The return equations alone have not been shown to select these observables uniquely. Once specified, [bu_mask](../bsd-general/BUMask.lean#L25), [bb_unique](../bsd-block/BBUnique.lean#L26), [biv_joint](../bsd-inversion/BIvJoint.lean#L47) and [bo_replace](../bsd-order/BOThin.lean#L50) rule out adjusting the mask, normalized coefficients or layer representatives to change the answer.

The [paper's common-span argument](../../papers/bsd-compact-dual/tex/main.tex#L324) begins with one finite span and specifies the role of its radical. The [elliptic application](../../papers/bsd-compact-dual/tex/main.tex#L614) discusses agreement at the local nodes. Our Lean statement asks whether the two tests agree at every depth. It takes no common-rank assertion as a premise.

## Which conjunctions were checked?

[review_support.py](review_support.py) follows theorem types and definition bodies in the checked inventories. In the preceding kernel, 109 such declarations in `RH` reach both `BUIndependent` and `BOThin`. Removing the ones that reach another such declaration leaves eight definitions and four theorem statements. The table records what reading those twelve reveals. The index is a search aid and cannot decide provability. I also checked the broader group that reaches the underlying freedom test, including conditional results like [bop_slice](../bsd-opposite/BOpSlice.lean#L32).

| Declarations | Restriction on a single candidate |
| --- | --- |
| [BUClaim](../bsd-general/BUClaim.lean#L20) | The equivalence being asked for. Defining it supplies no proof. |
| [BGdSame](../bsd-grids/BGdSame.lean#L25), [BIvJoint](../bsd-inversion/BIvJoint.lean#L24), [BLCompare](../bsd-affine/BLCompare.lean#L22) | Pin the candidate or transport both readings. Each preserves the two decisions separately. |
| [BBLayer](../bsd-block/BBLayer.lean#L33) | Any positive independent depth gives a lower bound on certain weights. The remaining signed middle sum has a separate upper bound to prove. |
| [BSpTest](../bsd-spacing/BSpTest.lean#L22), [bsp_pick](../bsd-spacing/BSpSame.lean#L80), [bcn_pick](../bsd-center/BCnMark.lean#L57), [bcn_sample](../bsd-center/BCnSample.lean#L43) | A selection constrains the prime columns. Tests of growth on slices transfer an eventual bound or characterize it. The bound still needs a supplier. |
| [BInSeed](../bsd-intersections/BInSeed.lean#L20), [BPoEight](../bsd-poles/BPoEight.lean#L32) | A particular equation has a free point and comparison identities. The moving-window condition itself remains to prove. |
| [bex_checks](../bsd-excursion/BExChecks.lean#L40) | Under its reach condition a whole collection of prime-cube checks at every positive depth is equivalent to having a **first** independent direction. |

In particular, [bsp_span](../bsd-spacing/BSpSame.lean#L91) can take arbitrarily many marks inside a single enlargement. [BGdPath](../bsd-grids/BGdPath.lean#L21) explicitly tests freedom over each successive span. Reusing one enlargement does not supply that test.

## A restriction that works on both readings

Write $F=\mathrm{BUCoeff}(A,B,h)$, $D$ for the existing divisor sum and $G=D^iF$. Fix any positive $t$. [BFsInside](BFsBase.lean#L34) retains the unit and all indices with every prime factor dividing $t$, including arbitrary powers and products. Call the retained entries $S$, padded by zero elsewhere. Call the complement $R$. An index with both retained and fresh prime factors belongs to $R$. The support of primes is finite even though the set of indices can be infinite.

1. [bfs_order](BFsOrder.lean#L54) proves $\mathrm{BOFades}(S,j)\iff j=0$. The proof removes one prime at a time. [bfs_cut](BFsCut.lean#L49) carries the original column rule and the correction for interchanging a removal and a divisor pass. At [empty prime support](BFsOrder.lean#L24), only the unit remains. A positive fading depth would force a negative entry.
2. [bfs_split](BFsSplit.lean#L77) now gives $\mathrm{BOThin}(G)\iff\mathrm{BOThin}(R)$. At every prime $p$ outside the support, $R(p)=G(p)$. [bfs_grid](BFsGrid.lean#L21) preserves the full ordered test with its particular span and marks. [bfs_rank](BFsGrid.lean#L34) proves that a passing grid for the double totals of $R$ at some $p$ dividing neither $h$ nor $t$ is equivalent to independence at depth $i$.
3. For another $j$ passes put $H=D^jG$, $V=D^jS$, $W=D^jR$. [bfs_sum and bfs_totals](BFsSum.lean#L21) prove $H=V+W$ entry by entry and at every double total. At every prime outside the support, [bfs_prime](BFsPrime.lean#L22) gives $V(p)=j$ and $W(p)=G(p)$ up to row agreement. The unit contributes once per pass. A passing grid on $W$ still tests the **earlier** depth $i$. If $j>0$ and $H$ is thin, both $V$ and $W$ fail thinness individually. Their signed totals must cancel to the required precision.

The support is universally quantified. It supplies no extra input to the original coefficient or its layer. The restricted rows are parts of that one layer. They need not themselves be admissible coefficients.

### A mixed index

For $y^2=x^3-x+1$, $i=0$, $t=5$, the only nonzero entries in $S$ through 35 are $S(1)=1$, $S(5)=-2$ and $S(25)=-1$. Take one further pass.

| Index | $V$ | $W$ | $H$ |
| --- | ---: | ---: | ---: |
| 7 | 1 | −4 | −3 |
| 25 | −2 | 0 | −2 |
| 35 | −1 | 4 | 3 |
| Double total through 35 | 395 | −387 | 8 |

At 35, divisors 1 and 5 give $1-2=-1$. The other divisors give $F(7)+F(35)=-4+8=4$. At 7, taking the complement **after** the pass gives $-3$. Taking it **before** the pass gives $-4$. [test_readings.py](test_readings.py) checks this example and finite identities on four equations. A small value at one endpoint proves no eventual bound.

## The missing uniformity

The original double total is $T_G(n)=\sum_{d=1}^n(n+1-d)G(d)$. If $t$ is a common multiple of $1,\ldots,n$, [bfs_prefix](BFsPrefix.lean#L21) gives $T_S(n)=T_G(n)$ up to row agreement. [bfs_uniform](BFsPrefix.lean#L36) proves the resulting exact equivalence with the growth test.

For each fixed $t$ and positive magnification $m$, the fixed-support theorem supplies a cutoff $b(t,m)$ for $m|T_S(n)|\le n^2$. The original test requires a single $b(m)$ working for every $n\ge b(m)$ and every $t$ covering that $n$. The existing proof allows the first cutoff to depend on $t$.

At depth zero the empty chain always exists. Even here the single cutoff remains to prove. At each successor [bu_step](../bsd-general/BUClaim.lean#L37) asks whether one further free enlargement is equivalent to the bound after one further divisor pass. This is the outstanding implication in each direction.

## Verification

From the compact-dual root run the following. The guard serializes Lean builds and limits allocation and RSS to 9,536 MiB. The numerical examples and review index are outside the proof.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B bsd-finite-support/check_support.py --build
python3 -B bsd-finite-support/check_support.py --replay
python3 -B bsd-finite-support/check_support.py --inventory
python3 -B bsd-finite-support/test_support.py -v
python3 -B bsd-finite-support/test_readings.py -v
python3 -B bsd-finite-support/review_support.py
```

The [fresh replay](../verification/bsd-finite-support/replay.txt#L6167) rebuilt 1,531 sources. The guard stopped two inherited files after object write, [BXLocal](../verification/bsd-finite-support/replay.txt#L2630) and [BViReturn](../verification/bsd-finite-support/replay.txt#L5997). The checker discarded those outputs and compiled both again under the same guard. All 38 local declarations reported no axioms. The empty kernel checked 10,321 declarations, verified the three input domains and rejected a corrupted proof of `bfs_return`.

The [general proof inventory](../verification/bsd-finite-support/summary.json) has 7,069 declarations, including 5,660 theorems, without Lean natural numbers or the concrete field model. The inherited 82 host declarations, 14 project primitives and 13 generated recursors remain. The closed witness uses the earlier concrete model separately. The review index now finds 111 joint declarations with the same twelve innermost ones.

The three locked sources match `4fe8bb34e` byte for byte. All eight evidence checks passed, including the full saved inventory comparison and rejection of an extra premise. Seven datum tests, 134 thermal tests and three finite example tests also passed.
