# What happens if we measure the chord again?

[The first measurement](../bsd-companion/README.md) keeps the squared slope of a chord through the anchor and the difference of the ordinates. This gives a point on a second cubic. Draw the same kind of chord there. **The resulting position, in the original units, is exactly the abscissa obtained by taking the tangent at the starting point.** This holds for every nonzero count $d$ in the existing family $Y^2=X^3+d^3$.

There is a direct way to ask about generation. Take three points related by the line rule on the original cubic, all away from the anchor. At each position ask whether a chord from the other cubic produces that point or its partner. If all three answers are negative, no single point together with the anchor generates the first two. [The precise test](BWTriple.lean) derives this implication from the two return laws. Its hypothesis about the particular points is essential.

The same second equation, tested by remainders, gives the coefficients already derived from the prime counts. [What these results identify](IDENTIFICATION.md) explains the relation to BSD. Even after identifying the two quantities separately in ordinary mathematics, equality of the number of rational directions and the global order of vanishing remains open in general.

## Start with the same two tables

[The paper](https://zenodo.org/records/20807682) and the [local claim table](../../papers/bsd-compact-dual/claims.md) motivate the search for two readings of one object. The [complexity question](../bsd/README.md#what-survives-a-repeated-reading) suggests testing which distinctions survive repetition. Here the choice to repeat the measurement is exploratory. It introduces no premise about rank, multiplication of points or an analytic function.

[bw_return](BWReturn.lean) starts at the original input of [polar_select](../polarization/RHPolarSelection.lean#L46). For each diagonal unit it recovers the origin and the two tables. It proves [BWResult](BWReturn.lean) before recording the result. [bw_model](BWModel.lean) gives the closed instance. The earlier [directions theorem](../bsd-directions/BNReturn.lean) is retained. For each turn the RH prime $1+i$ gives norm two. The other constants use the same rows. We use [rational rows](../number-theory/CountField.lean), [divisibility](../number-theory/CountDivisorRead.lean) and [the prime update](../bsd-product/BXRule.lean). All equalities of coordinates below denote row agreement.

Write $R=X+d$, $A=3d$, $J=3d^2$. The anchor is $(-d,0)$. The two equations are
$$
Y^2=R(R^2-AR+J),\qquad B^2=V((V+A)^2-4J).
$$
The package obtains the constants and proves the comparisons for every choice of their representatives. A live position means $R\ne 0$ or $V\ne 0$ on the respective side.

## Return to a point

On the first cubic two live positions $R,S$ of a chord of slope $m$ through the anchor give $V=m^2$ and $B=m(R-S)$. [bw_track](BWFirst.lean) gives $RS=J$ and $R+S=V+A$. [BWChord](BWChord.lean) asks for two distinct live points on the second cubic with common slope $v$ from zero. It reports $T=v^2$ and the difference of their ordinates $U$. Calling their positions $V,Z$, the [observations](BWChord.lean) force
$$
VZ=-J,\qquad V+Z=T-2A,\qquad U=v(V-Z).
$$
A [partner](BWPartner.lean) exists for each live starting point on this side. Its position $-J/V$ cannot coincide with $V$.

Taking the second discriminant gives $U^2=T((T-2A)^2+4J)$. At $T=4R$, $U=8Y$, [bw_twice](BWTwice.lean) identifies this equation with the original point test, even at the anchor. At a live position we can ask a stronger question. Does a pair of actual points produce these values? [bw_reverse](BWImage.lean) recovers exactly the original points for which $R$ is a rational square. This includes the specified ordinate.

Allow exchange with the partner on each side. Since $RS=3d^2$ and $VZ=-3d^2$, [bw_left and bw_right](BWFrom.lean) give these exact tests.

| Point to recover | A chord gives the point or its partner precisely when |
| --- | --- |
| Original | $R$ or $3R$ is a square |
| Companion | $V$ or $-3V$ is a square |

The tests apply to all live points of the respective equations. Restricting to the first chord image on the companion would discard the negative answers there.

## Return to a step

Let $p$ be the tangent slope at the original point. [bw_intercept](BWIntercept.lean) gives $2m(p-m)=R-S$. Because $v=B/V$, the next slope is $2(p-m)$. [bw_turn](BWSquare.lean) then gives
$$
T/4-d=(p-m)^2-d=p^2-2X.
$$
[bw_cycle](BWCycle.lean) proves both directions for every first observation, including the existence of a point at the returned position. [bw_step](BWVisit.lean) compares the two steps even at the anchor, where neither affine step is possible. [bw_visit](BWVisit.lean) proves the generated visits agree for arbitrary repetition. Both rules allow either ordinate over the returned abscissa. This does not assert equality of signed outputs.

## Three failed returns

[BWCover](BWCover.lean) uses the two points producing a return, with the option of exchanging the target for its partner. [BWThree](BWTriple.lean) asks for the failure of this test at each of three positions. It mentions neither squares nor generators.

Suppose the first two points and the third abscissa satisfy [the line rule](../bsd-lines/BJRule.lean). Use any point over that abscissa. For nonzero distances $r,s,t$, [the earlier proof](../bsd-directions/BNThird.lean) gives $rst$ square. By [bw_product](BWCover.lean), testing the product $rs$ for a square up to the factor three gives exactly the answer for $t$. This proves
$$
\text{three failed returns}
\iff
\text{none of }r,s,rs\text{ is a square or three times a square}.
$$
The right side is [BNDistinct](../bsd-directions/BNRead.lean). Given any proposed seed, [the earlier separation proof](../bsd-directions/BNSeparate.lean) now supplies a family containing it and the anchor, closed under the line rule, that misses at least one of the two points. This is a sufficient obstruction. The cases [217](../bsd-directions/ORDER.md) and [37](../bsd-directions/THIRTY-SEVEN.md) illustrate why the other cubic matters too.

## Return to the prime counts

[BWMod](BWMod.lean) compares the second discriminant product with the ordinate square by their remainders. Here we test the equation on all cells, including those outside the rational chord image. [bw_measure](BWMeasure.lean) supplies the common scale
$$
T((T-6d)^2+12d^2)=64(X^3+d^3),\qquad U^2=64Y^2.
$$

* At odd primes [bw_local](BWLocal.lean) cancels the scale. [The cell and count comparisons](BWCount.lean) preserve the original enumeration of inputs.
* At two every scaled cell passes. Including the extra unit gives [five versus three](BWTwo.lean). For every positive modulus $p$, even composite, [bw_scaled](BWLocal.lean) recovers the original test by using modulus $64p$ on the scaled values.
* [bw_rule](BWRule.lean) proves equivalence for every relation following the prime update. Both omit primes dividing $6d$, setting the coefficient at every index divisible by any of them to zero. [bw_coefficient](BWRule.lean) therefore recovers the full earlier product at positive indices, including all retained prime powers.

The [separate comparison of total counts on the companion](IDENTIFICATION.md#what-survives-at-a-prime) is an ordinary argument. The Lean comparison here uses the discriminant **after two measurements** on the original cells.

## Verification

Run from the project root.

~~~sh
python3 -B bsd-reversal/check_reversal.py --build
python3 -B bsd-reversal/check_reversal.py --replay
python3 -B bsd-reversal/check_reversal.py --inventory
python3 -B bsd-reversal/test_reversal.py -v
~~~

All 27 new modules built separately. Lean reported no axioms for all 54 theorems and 17 definitions. The [fresh replay](../verification/bsd-reversal/replay.txt#L3048) built 689 sources, compared all three binder domains of [bw_return](BWReturn.lean#L74) with the locked input and rejected a corrupted proof. Its general proof uses 5,021 declarations including 4,045 theorems without Lean natural numbers or the field model. With the closed instance, the empty kernel checked 8,273 declarations including 6,486 theorems. The [inventory](../verification/bsd-reversal/summary.json) records 82 inherited host declarations and 14 project primitives. Their elimination remains open.

The guard discarded and retried BWTwice during the separate build and HNTotal, BRSlope and BWMeasure during replay. All retries succeeded. The saved inventory comparison and [15 tests](test_reversal.py) passed. Ten test the readings in exact arithmetic. Five check the evidence, including rejection of an extra premise, conclusions removed from the statement, measurements made dependent on their answers and changes to an inherited declaration. The preceding 386 tests also passed, including the datum lock checks.
