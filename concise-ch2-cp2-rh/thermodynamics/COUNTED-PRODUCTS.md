# Two products from the same finite measurements

At the first positive peak the product of the form diagonals is $9$. The calibrated product of the measured shell totals is $1/144$. Which of these counts states? The [earlier count test](SHELL-TOTALS.md#can-either-product-be-the-number-of-states) rules out both products as whole counts at all later peaks. The [new comparison](ThermalWindowReturn.lean#L28) finds a shared denominator by counting ordered reports. Each product is a ratio of two such counts. The ratios are independent of how finely the same measurements are resolved.

## Which reports are counted?

Take a positive retained observation with peak squared radius $m$. Write $h=1+m$ and $g=3h$. The four measured quadrances and their two differences are

| Pair | First | Second | Difference |
| --- | ---: | ---: | ---: |
| Outer | $Q_1=2T=3m/g$ | $Q_2=4T/3=2m/g$ | $d=m/g$ |
| Contact | $q_1=2S=3/g$ | $q_2=4S/3=2/g$ | $u=1/g$ |

A positive projection step that reaches both contact quadrances must also reach the unit and both outer quadrances. The [largest possible step](RESOLUTION.md#how-much-of-the-temperature-data-selects-a-grid) is the contact difference $u$.

At a given boundary, count the [actual projection steps](ThermalWindow.lean#L19) ending at or before it. The proof shows that if the step width is $z$ and the boundary is $az$, the possible starting indices are exactly the counts $i<a$. For two such ranges of positive lengths $h_1,h_2$, the [index](ThermalRectangle.lean#L22) $h_2i+j$ runs over every count below $h_1h_2$ once, up to row agreement. [Pairing two pairs](ThermalWindowBox.lean#L24) counts ordered reports at four boundaries. This is the specific observation we choose to examine. The definition prescribes neither its size nor the products it will recover.

Use the step $u$. Here are the three sets of boundaries and the resulting numbers of reports. Each boundary contributes a factor equal to its length in steps.

| Count | Four boundaries | Sizes of the ranges | Product |
| --- | --- | --- | --- |
| $W$ | $1,1,1,1$ | $g,g,g,g$ | $g^4$ |
| $D$ | $1-Q_1,1-Q_2,1-q_1,1-q_2$ | $3,m+3,3m,3m+1$ | $9m(m+3)(3m+1)$ |
| $J$ | $d,d,u,u$ | $m,m,1,1$ | $m^2$ |

The two numerators [also have independent forms](ThermalWindowMinimum.lean#L25). The full count $W$ is the square of the ordered [projection count](PROJECTION-COUNTS.md) at squared radius $g-1$. The difference count $J$ is the square of the original peak reading $m$.

## What identifies the products?

Let $N$ be the product of the four form diagonals. Let $Z$ be the least upper value of the products of two emitted differences at a common output, as in [the shell measurements](SHELL-TOTALS.md). The [joint calculation](ThermalWindowJoint.lean#L26) gives

$$
\boxed{DN=W,\qquad DZ=J.}
$$

For one cell, let the quadrance occupy $j$ steps, its spread $b$ steps and the whole unit $n$ steps. The [cell equations](ThermalWindowCell.lean#L20) give $(1+p)b=n$ and $pb=j$ for squared radius $p$. Multiplying the first equation across the four cells gives $DN=W$.

For each pair the two quadrances are three and two times the same difference. Their squared radii are [three and two times the calibrated readings](ThermalWindowFit.lean#L27) $Y,B$. If $a$ steps make the difference, the second cell equation at each of the two cells therefore gives

$$
Yb_1=a,\qquad Bb_2=a.
$$

The calibrated total of this pair is $Y-B=YB$. The two spread counts times this total give $a^2$. Taking both pairs together gives $DZ=J$. This argument uses the measured totals directly. The earlier conversion between $N$ and $Z$ is unnecessary.

The [uniqueness test](ThermalWindowBox.lean#L32) allows a candidate pair of scalars and any representatives of the three counts from the same measurements. Both equations hold exactly when the two candidates agree with $N,Z$ respectively.

## What changes on a finer grid?

If it takes $k$ steps to cross the contact difference $u$, [the new counts](ThermalWindowFactor.lean#L25) are

$$
(D',W',J')=k^4(D,W,J).
$$

At $k=1$ all three counts are least. Each increases strictly for $k>1$. [Every positive count multiplier](ThermalWindowRealize.lean#L24) occurs on an actual projection grid. Both ratios survive the change of resolution.

For $m=1$, the step is $1/6$ and $(D,W,J)=(144,1296,1)$. Halving the step multiplies all three counts by $16$. The [closed example](ThermalWindowModel.lean#L24) realizes the two resolutions at the same observation. At $m=64$ the ratios are $160655625/827584$ and $64/116379$. [Exact tests](test_thermal.py#L1967) enumerate small ranges and [compare both products](test_thermal.py#L1991) at several resolutions.

These counts answer a question about distinguishable ordered reports. Whether they enumerate physical states, or whether any one count must define a physical entropy, remains open.
