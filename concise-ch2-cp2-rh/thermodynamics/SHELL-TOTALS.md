# The shell totals and the entropy product

A contact and a peak give two different ways to measure the same four shells. The first multiplies the two calibrated totals of the weighted radial intervals. Call this product $Z$. The second multiplies the four compact form diagonals. Call this product $N$.

**Under retention, $Z$ falls and $N$ rises.** Their conversion factor is fixed by the geometry and changes at every positive continuation. Neither is a literal finite count of states from the second positive stage onward.

| Peak squared radius $m$ | Shell product $Z$ | Form product $N$ |
| --- | --- | --- |
| $1$ | $1/144$ | $9$ |
| $64$ | $64/116379$ | $160655625/827584$ |

[The main theorem](ThermalMassReturn.lean#L26) starts with the [locked input](../polarization/RHPolarSelection.lean#L46). [The closed example](ThermalMassModel.lean#L24) supplies two actual retained collections, a finite observation below the total, and a measured cell for their quotient. The example uses the [existing field witness](README.md#where-built-in-natural-numbers-enter). The numbers in the table follow by substitution and have [exact rational checks](test_thermal.py).

## Do the totals describe a common observation?

Each ratio has two channels. Their calibrated totals are $Y,B$, with difference $Z_T=Y-B=YB$ for the outer ratio and $Z_S$ defined in the same way for the contact. For any fixed counts in the positive range, the [earlier proof](README.md#the-total-over-diagonal-outputs) identifies each difference as the least upper value of finite weighted readings on diagonal outputs.

An upper value for each measurement separately leaves a question. Could one require an output on which the other reading is small? [EmittedProduct](ThermalMassPoint.lean#L30) requires that both measurements use the very same $x=K(z,z)$. Each measurement has its own repetition count. Both use the same amplitude count $2(1+m)$.

[The joint proof](ThermalMassSup.lean#L24) shows that the products at common outputs have least upper value $Z=Z_TZ_S$. Every finite product is positive and strictly below $Z$. Every positive scalar tolerance is attained. The proof works uniformly over [all covering reports](ThermalMassFamily.lean#L23) that compose on measured products and pass the two endpoint comparisons. It constructs reports passing both tests.

To see why the same point suffices, let $a+u=Z_T$ and $b+v=Z_S$ with $a,b$ finite readings. [The exact difference](ThermalMassGap.lean#L24) is

$$
Z-ab=av+u Z_S.
$$

Given $\varepsilon>0$, use $h=\varepsilon/(Z_T+Z_S)$. Each [individual measurement](ThermalMassThreshold.lean#L23) supplies a diagonal threshold above which its gap is below $h$. An actual emitted point has diagonal above the sum of the thresholds. At this point $u,v<h$ and $Z-ab<\varepsilon$. This argument ranges over all diagonal outputs. It makes no assumption that a single retained trajectory reaches every scalar precision.

## What fixes the conversion?

Use the [coupled measurements](COUPLED-ENTROPY.md). Write $m,p$ for the first squared radii and $q,j$ for the second. Put

$$
mp=1,\quad F=(1+m)(1+p),\quad G=(1+q)(1+j),\quad N=FG.
$$

[Matching the measured radii](ThermalMassRadii.lean#L41) with the unique calibrated channels gives $m=3Y$ and $q=2B$ at the outer ratio, hence $6Z_T=mq$. At the contact $6Z_S=pj$. Multiplying gives $36Z=qj$.

The [spread equations](ThermalCoupledProducts.lean#L24) supply $3(2+q+j)=4G$ and $(3F+4)G=9F$. Combine the first with the direct expansion $G=1+q+j+qj$. It follows that $G+3qj=3$. Substitution in the second gives the [three identities](ThermalMassIdentity.lean#L26)

$$
\boxed{G+108Z=3,\qquad 9(3F+4)Z=1,\qquad N=(9F)^2 Z.}
$$

In particular, the first equation expresses an exact exchange. It does not identify $G$ or $108Z$ with physical energy. [Both previously measured energy sums](COUPLED-ENTROPY.md#products-sums-and-energy) increase.

## What happens to the entropy change?

Let $A=m+p+q+j$. Use primes for a later collection. The two individual expressions for inverse ratio times raw energy add to $4+A$. In conventional notation the change of their sum plus the logarithm of the raw product would be

$$
\Delta A-\log C,\qquad C=Z/Z'=(3F'+4)/(3F+4).
$$

Lean compares measured intervals directly. [The quotient](ThermalMassRatio.lean#L25) is the form diagonal of an actual cell. Its squared radius $h=C-1$ satisfies

$$
(3F+4)h=3(F'-F).
$$

Since $3F+4>3$ and the sum $q+j$ increases, [the comparison](ThermalMassOrder.lean#L25) gives

$$
0<h<F'-F<A'-A .
$$

The direct radial interval for $C$ is $[1-1/C,h]$. Its upper endpoint is strictly below $\Delta A$. For every enlarged or subdivided interval, the **lower** endpoint is smaller than $\Delta A$ as well. This proves a positive change using the direct interval and preserves compatibility with all the other readings. Neither a scalar logarithm nor convergence of an external integral enters the proof.

## Can either product be the number of states?

[The first obstruction](ThermalMassSize.lean#L24) is $0<Z<1$. For $N$ the obstruction is arithmetic. Write $D=3F+4$. Since $mF=(1+m)^2$ and $DG=9F$, clearing the denominators gives

$$
m\big((mD)N\big)=9(1+m)^4,\qquad mD=3(1+m)^2+4m.
$$

If $N$ is a recovered count, so is $(mD)N$. [Two applications of the square identity](ThermalMassCounts.lean#L23) construct a count $b$ with $(1+m)^4=1+mb$. Therefore $m((mD)N)=9+m(9b)$. The positive difference between these two multiples is itself a recovered multiple. [Thus $m$ divides nine](ThermalMassDivides.lean#L59).

The compact diagonal of any positive peak is $(1+m)^3$. It remains present through every positive continuation, so the [later squared radius](ThermalMassSize.lean#L45) exceeds nine. [The stage theorem](ThermalMassStages.lean#L25) rules out the later $N$ as a recovered count. The initial $N=9$ explains why one stage alone would have missed the obstruction.

This tests equality with a count in the recovered unit. A [separate counting argument](PROJECTION-COUNTS.md) recovers the number of ordered projection reports on a count shell. The single and paired counts together give the curvature increment across a unit interval in squared radius. The measured weight of that interval falls short of the paired count by exactly $1/6$. The product of two measured readings is a specified operation. Its least upper value and conversion are forced for that operation. There is no assumption of statistical independence or that a physical state space is a Cartesian product. Identifying physical multiplicity and deciding whether the datum requires retention as an evolution remain open.

[Counting the reports within the four spreads](COUNTED-PRODUCTS.md) gives a common denominator for both products. The corresponding numerators count reports within the whole unit and within the two quadrance differences. The equality of ratios persists on every grid reaching the two contact quadrances.
