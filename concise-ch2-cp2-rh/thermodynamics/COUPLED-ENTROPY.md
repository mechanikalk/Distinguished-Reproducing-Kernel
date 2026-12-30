# When the outer measurement warms and the inner one cools

The outermost retained point and its nearest contact give two readings that move in opposite directions. What happens when we read their four measured shells together?

**The combined entropy intervals move up.** At the first positive stage the four cells give $[14/3,6]$. The next retained compact diagonal is $8$. It lies strictly above this interval and strictly below the next interval. [The general proof](ThermalCoupledReturn.lean#L28) puts an actual retained output between the two direct intervals for every positive continuation, at every recovered unit.

The proof starts at the [locked datum](../polarization/RHPolarSelection.lean#L46). It constructs the collections by [retaining all evaluations](README.md#repetition-and-exact-return) from the blank. No trajectory, temperature or increase is part of the input. Retention specifies which collections we compare. Whether it describes physical evolution remains open.

## What fixes the two readings?

At a positive stage, write $m$ for the largest squared radius and $p$ for the least squared radius of a point touching the collection. [The contact theorem](ThermalRetainedContact.lean#L24) supplies both points and gives $mp=1$. Each is the first squared radius of a measured pair of modes. Write $T,S$ for the two ratios and $q,j$ for the second squared radii.

| Measurement | First squared radius | Second squared radius | First quadrance | Second quadrance |
| --- | --- | --- | --- | --- |
| Outer | $m$ | $q$ | $2T$ | $4T/3$ |
| Contact | $p$ | $j$ | $2S$ | $4S/3$ |

For a squared radius $r$ the quadrance is $r/(1+r)$. The [complement proof](ThermalCoupledComplement.lean#L24) uses the reciprocal first radii to recover

$$
2T=\frac{m}{1+m},\qquad 2S=\frac{1}{1+m},\qquad 2T+2S=1.
$$

In particular the first quadrances add to one and the second quadrances add to $2/3$. The sum of all four is always $5/3$. Complementarity follows before any comparison of stages. On the [least measured partition carrying the two contact quadrances](RESOLUTION.md#how-much-of-the-temperature-data-selects-a-grid), the contact readings have ranks $3$ and $2$, the outer readings have ranks $3m$ and $2m$, and the unit has rank $3(1+m)$. This recovers the same shift from the sum of four ranks.

[CoupledModes](ThermalCoupledModes.lean#L24) records the two measurements, adds squared radii and energies and multiplies form diagonals. The definition contains no reciprocity, energy shift, entropy test or growth condition. With $mp=1$, [uniqueness](ThermalCoupledUnique.lean#L26) gives the same rows for both ratios and all eight joint readings below for any realization of those first radii. Equality here means agreement on contacts.

## Products, sums and energy

Group the four cells by their position in each pair. The two products and the corresponding sums are

$$
F=(1+m)(1+p),\quad G=(1+q)(1+j),\qquad a=m+p,\quad b=q+j.
$$

Write $A=a+b$ and $N=FG$. The [product identities](ThermalCoupledProducts.lean#L24) give

$$
F=2+a,\qquad mF=(1+m)^2,\qquad
3(2+b)=4G,\qquad \frac{9}{G}=3+\frac4F.
$$

The last equation follows by taking the products of the two first spreads and the two second spreads. They are $1/F$ and $1/G$. Since $2T+2S=1$, expanding $(1-4T/3)(1-4S/3)$ gives $(3+4/F)/9$. [Lean clears the denominators](ThermalPairTransfer.lean#L49) to get $(3F+4)G=9F$.

For increasing positive counts $m<n$, the gain in $m$ exceeds the loss in $1/m$. Thus $a$ and $F$ rise. The spread equation forces $G$ to rise with $F$, so $b$ rises too. [All six readings](ThermalCoupledOrder.lean#L26) increase strictly. This order holds even for counts that never occur as consecutive peaks.

The normalized sum $U$ and the raw sum $V$ are measured separately,

$$
U=T(m+q)+S(p+j),\qquad V=T(2+m+q)+S(2+p+j).
$$

[Their relation](ThermalCoupledEnergy.lean#L43) is $V=1+U$ and $4V=2A+b$. Hence both sums [increase by exactly the same positive amount](ThermalCoupledOrder.lean#L62). Neither sum can be a conserved total along a positive continuation. The two ratios themselves [exchange equal amounts](ThermalCoupledRatios.lean#L24).

## Why the direct intervals separate

For a cell with squared radius $r$, the radial interval is $[r/(1+r),r]$. The [entropy construction](README.md#adding-the-product-reading) shifts a radial interval for $N$ by $A$. Joining the four cells gives the [specific interval](ThermalCoupledBand.lean#L38)

$$
I_m=[A+5/3,\,2A].
$$

Let $h=1+m$. The second squared radius of each pair is strictly smaller than its first. Since $m$ is a positive count and $p=1/m$, we have $0<b<a\le h$ and $h\ge2$. Consequently $A<2h\le h^2$ and $2A<2h^2\le h^3$.

The compact diagonal of the peak is $d=h^3$. [Retention](ThermalBandJump.lean#L24) keeps this very point through any positive number of subsequent evaluations. The later peak has squared radius $n\ge d^2$. Writing $A'$ for the later sum gives the [strict separation](ThermalCoupledGrowth.lean#L26)

$$
\max I_m=2A<d<d^2\le n<A'<A'+5/3=\min I_n.
$$

For example, $m=1$ gives $p=1$, $q=j=1/2$, $A=3$, $N=9$, $U=3/4$ and $V=7/4$. The next peak has squared radius $64$. In contrast, the direct intervals at $64$ and $65$ overlap. An arbitrary larger count need not be the next retained squared radius. [Exact rational tests](test_thermal.py) check both situations.

## What the order says about other intervals

For the measured outer and contact factors, [every combined interval](ThermalCoupledCut.lean#L25) splits into a sum of one entropy interval from each factor. Conversely every such sum is allowed. The [comparison for arbitrary intervals](ThermalCoupledEntropy.lean#L25) puts every earlier lower endpoint strictly below every later upper endpoint. Enlarged intervals may overlap. The stronger separation above uses the four actual cells.

[The stage theorem](ThermalCoupledStages.lean#L25) supplies the two measurements at any positive stage and after any positive continuation. [The closed example](ThermalCoupledModel.lean#L24) exhibits the first two stages on one solution. The field witness for this example uses [Lean natural numbers](README.md#where-built-in-natural-numbers-enter). The general argument uses recovered counts.

The [comparison with the calibrated shell totals](SHELL-TOTALS.md) derives the exact conversion between the two products. Neither is a finite count in the recovered unit from the second positive stage onward. Identifying a physical measure and determining whether any dynamics or reset follows from the datum remain open.
