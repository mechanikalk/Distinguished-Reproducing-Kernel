# Which changes in a coefficient follow the chord law?

At $d=217$ take the two points $(-42,3185)$ and $(1302,47089)$ on $Y^2=X^3+d^3$. The chord has slope $98/3$. The three distances $X+d$ are
$$
175=7\cdot5^2,\qquad 1519=31\cdot7^2,\qquad 217/9=217\cdot(1/3)^2.
$$
Use the factors $7,31,217$ to change $d$, one factor $g$ at a time. At a prime $p$, ask whether $3$ divides $1+p-a_p(d)$ and ask the same question at $dg$. Record a change as $1$ and agreement as $0$.

| Divisor $g$ | Change at $97$ | Change at $37$ |
| --- | ---: | ---: |
| $7$ | 1 | 0 |
| $31$ | 0 | 1 |
| $217$ | 1 | 1 |

**The third row is the sum of the first two modulo two.** [BTLine](BTLine.lean) gives the rule on every eligible chord and tangent. The two distinct nonzero rows rule out generating the two starting points by one seed together with the anchor. [BTPoints](BTPoints.lean) proves the general implication. [Exact arithmetic tests](test_rotation.py) check the numbers in this example independently of Lean.

The [ordinary identification](IDENTIFICATION.md) explains how far this goes toward BSD. One coefficient index per prime factor of $3d$ separates all the relevant rational classes. The [construction from the rotation](IDENTIFICATION.md#choose-indices-from-the-rotation-itself) uses quadratic reciprocity and allows composite indices. The two numbers of **attained** patterns then give the arithmetic rank by two-isogeny descent. The order of the full series at the center is still a separate question.

## Start at the same datum

[bt_return](BTReturn.lean) has the input of [polar_select](../polarization/RHPolarSelection.lean#L46). The two return laws and a positive entry give a unit. At every unit the proof obtains the origin and the two tables, proves [BTResult](BTReturn.lean), and then records it. [bt_model](BTModel.lean) supplies a closed instance.

The [paper](https://zenodo.org/records/20807682) asks for two readings of the same object. The [local manuscript](../../papers/bsd-compact-dual/tex/main.tex#L614) moves from common local nodes to a common rank. Here we test which distinctions actually survive a repeated reading, following the [complexity question](../bsd/README.md#what-survives-a-repeated-reading). The choice to compare $d$ and $dg$ is exploratory. The results require no new input about primes, an elliptic group or a determinant.

* For every turn, the RH construction supplies $1+i$ of norm two. Add the unit to obtain three. The [count division](../number-theory/CountDivisorRead.lean) and the [prime update](../bsd-product/BXRule.lean) use the same operations.
* For every positive count $d$, keep the earlier [two chord readings](../bsd-reversal/README.md). In ordinary coordinates write $R=X+d$ and $J=3d^2$. The original equation is $Y^2=X^3+d^3$. Its companion is $B^2=V(V^2+6dV-J)$. Coordinate equalities refer to row agreement.
* [BTMark](BTMark.lean) uses only the coefficient and divisibility test. [BTRoot](BTRoot.lean) asks for a square modulo $p$. Neither definition uses the other. [BTShift](BTShift.lean) means the two marks agree. Its negation is a change.

## Why three?

Use primes $p$ missing $6d$ with a nontrivial cube root of one $h$ modulo $p$. [bt_sample](BTSample.lean) supplies such a prime at which three also passes the mark. Take $t=2d$, $h=3t^2$ and a prime factor of $h^2+h+1$. This factor misses $6d$ and $h$ differs from one modulo it. Since $h^4$ agrees with $h$, the square of $h^2$ agrees with $3t^2$.

At every such rotation, multiplication by $h$ sends a cell $(x,y)$ to $(hx,y)$ without changing its answer on the original equation. [bt_three](BTThree.lean) removes three seen rows from a count and shows that every remaining cycle stays intact. Applied to the nonzero residues it gives $3\mid p-1$. Applied to the [hits away from zero](BTAction.lean) it makes their count divisible by three.

The [zero column](BTZero.lean) contributes two hits when $d$ is square modulo $p$ and none otherwise. Include the extra unit in the point count $N$. The [tally](BTTally.lean) gives only remainders zero and one, whereas $1+p$ has remainder two. The existing product coefficient obeys $N+a_p(d)=1+p$ by [bt_at](BTMark.lean). Thus this coefficient is nonzero and
$$
3\mid 1+p-a_p(d) \quad\Longleftrightarrow\quad d\text{ is square modulo }p.
$$

[bt_full](BTFull.lean) uses two scans of $r^2$ and $xr^2$ when $x$ fails the square test. Every output occurs at most twice and the two scans fill the available places. [The product rule](BTProduct.lean) follows for nonzero residues. In particular, [BTLocal](BTLocal.lean) proves agreement under multiplication by $g$ exactly when $g$ is square modulo $p$, and the changes for two multipliers add modulo two. At $p=5$ cubing admits no such rotation. The mark agrees for $1$ and $2$ there although $2$ fails the square test.

## Which multipliers come from the points?

On the original cubic every $R\ne 0$ has [a representation](BTOriginal.lean) $R=g b^2$ with $g$ a positive divisor of $J$ and $b$ rational. On the companion the two live positions $V,Z$ have product $-J$. [bt_companion](BTCompanion.lean) represents the positive position in the same way. Every selected prime misses every such $g$.

1. [bt_agree](BTAgree.lean) gives the same coefficient comparison for two represented positions whose product is square. This includes two choices of divisor for a single position. [bt_choice](BTAgree.lean) shows that the two descriptions on the companion always pick the same positive position.
2. The [earlier line calculation](../bsd-directions/BNThird.lean) makes the product of the three distances on the original cubic a square. When all three are nonzero, apply agreement to the product of the first two and the third. [bt_line](BTLine.lean) now gives the addition rule, even at a tangent.
3. On the original side allow exchange with the partner $J/R$. Use primes at which three passes. A [change](BTSeparate.lean) then rules out return even after exchange. If two changes each occur and the two patterns differ somewhere, [bt_detect](BTDetect.lean) gives the earlier obstruction to one seed. These witnesses can occur at different primes.
4. On the companion the positive position already accounts for the exchange. A change at any selected prime excludes both positions from the image of an original chord. The [two examples](IDENTIFICATION.md#two-checks-with-rank-two) show why the two cubics must be distinguished.

The Lean proof supplies a prime and proves these implications for all eligible primes. It does not supply primes with prescribed signs or assert that every divisor is attained. Neither a particular pair of points nor a chosen list of coefficient changes is assumed in the input.

## Verification

Run from the project root.

~~~sh
python3 -B bsd-rotation/check_rotation.py --build
python3 -B bsd-rotation/check_rotation.py --replay
python3 -B bsd-rotation/check_rotation.py --inventory
python3 -B bsd-rotation/test_rotation.py -v
~~~

All 34 new modules built separately. Lean reported no axioms for all 56 new theorems and 16 definitions. The [fresh replay](../verification/bsd-rotation/replay.txt#L3149) rebuilt 723 sources, compared the three input domains of [bt_return](BTReturn.lean#L61) against the locked theorem and rejected a corrupted proof. The guard discarded and retried BDLaw and BQBoxDiff after object writes. Both retries succeeded.

The general proof uses 5,100 declarations including 4,106 theorems without Lean natural numbers or the field model. With the closed instance the empty kernel replayed 8,352 declarations including 6,547 theorems. The [inventory](../verification/bsd-rotation/summary.json) records 82 inherited host declarations and 14 project primitives. Their elimination remains open.

The inventory comparison and [19 tests](test_rotation.py) passed. Fourteen use independent integer and fraction calculations, including the examples and the composite indices described in [the ordinary interpretation](IDENTIFICATION.md). Five examine the saved evidence, including changes to inputs, conclusions, dependencies and inherited declarations. The 401 preceding tests passed, including the datum lock checks.
