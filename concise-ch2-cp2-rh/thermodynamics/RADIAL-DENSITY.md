# Which density agrees with every shell interval?

At the first output the quadrance is $1/2$ and the form diagonal is $2$. The curvature reading is $4$. Multiplying it by the form diagonal gives $8$. Which of those numbers measures the change in shell weight per unit of quadrance?

A single interval can be misleading. Let $h$ and $H$ denote the lower and upper form diagonals.

| $h$ | $H$ | Weight | Change in quadrance | Weight per unit of quadrance |
| --- | --- | --- | --- | --- |
| $3/2$ | $2$ | $2/3$ | $1/6$ | $4$ |
| $7/4$ | $2$ | $79/192$ | $1/14$ | $553/96$ |
| $2$ | $3$ | $23/6$ | $1/6$ | $23$ |

The first interval fits $4$ exactly. The second requires a larger reading at the upper endpoint. The [general theorem](ThermalDensityReturn.lean#L27) shows that **only $8$ passes all the endpoint comparisons at this shell**. The same argument works at every shell, including the origin. The [closed example](ThermalDensityModel.lean#L23) exhibits an interval on each side of the unit with a strict rejection of the curvature reading on the left. The table illustrates the result with exact rational arithmetic.

## What is measured

At any recovered unit, write $h=1+r$ for the form diagonal, $r$ for the squared radius, $t$ for spread and $q$ for quadrance. The [measured coefficients](ThermalScale.lean#L41) satisfy

$$
ht=1,\qquad q+t=1,\qquad D=h^3,\qquad C=h^2,\qquad C+J=D.
$$

Here $D$ is the common kernel diagonal and $J$ comes from the curvature on the partner face. The [unweighted increments](README.md#before-applying-the-amplitude) satisfy $2F(h)=h^2-1$ and $6A(h)=(h-1)^2(2h+1)$. The unit calculation recovers the coefficients used in these readings.

For $h<H$ use the [existing interval weight](ThermalSubdivision.lean#L24) $W(h,H)$ and the two quadrances. The only new definition, [ShellSecant](ThermalDensityFacts.lean#L26), records the scalar $v$ in

$$
q(h)+\delta=q(H),\qquad \delta v=W(h,H).
$$

Both endpoints must be measured. [Existence](ThermalSecantExists.lean#L24) uses positivity of each difference. There is no density in the definition.

## Two ways to find the candidate

On the matched ball point, read the metric on its radial vector and on a perpendicular unit. The [geometric calculation](ThermalDensityGeometry.lean#L24) supplies these vectors and their readings $p,h$. The corresponding curvature component is $-J$. We have $hp=J$. The coefficient $l$ satisfying $tl=h$ is uniquely $C$. Thus the radial reading multiplied by this coefficient gives

$$
R=Cp=hJ=q h^4,\qquad D+R=C^2.
$$

The final equalities follow from the [diagonal and quadrance identities](ThermalDensityFacts.lean#L47). In ball coordinates $R=q/(1-q)^4$.

There is a separate [composition test](ThermalDensityOrders.lean#L24). Multiply any trial $a$ by the observed spread $t$. Use that result in the curvature slot when joining this shell with the reference shell at the unit. Agreement of both composition orders on one output forces $ta=J$. Since $ht=1$, this holds exactly when $a$ has the same row as $R$. Neither test needs an interval.

## Why every other value fails

Take the actual quotient shell $k$ with $hk=H$. Put $b=k-1$, $i=J(k)$ and $u=q(k)$. The [two endpoint measurements](ThermalSecantWidth.lean#L38) give $h\delta=u$ and $H\delta=b$. The [increment equations](ThermalIncrementCell.lean#L24) give

$$
0<A(k)<bi,\qquad u<F(k)<i .
$$

Use both transport identities $W=D(h)A(k)+J(h)F(k)$ and $J(H)=D(h)i+k^2J(h)$. Since $i=k^2b$, they give the [strict comparison](ThermalSecantInterval.lean#L25)

$$
\delta R(h)=uJ(h)<W(h,H)<bJ(H)=\delta R(H).
$$

These inequalities alone would leave a uniqueness question. The [separating shell construction](ThermalDensityBetween.lean#L25) answers it. For any nonnegative trial $a$, bisect the measured shell with diagonal $D(h)+a$ twice under multiplication. This produces an actual shell with diagonal $H$ satisfying

$$
H^4=D(h)+a=D(H)+R(H).
$$

* If $a>R(h)$ then $H>h$ and $D(H)>D(h)$. The interval from $h$ to $H$ gives $R(h)<v<R(H)<a$.
* If $a<R(h)$ then $H<h$ and $D(H)<D(h)$. The interval from $H$ to $h$ gives $a<R(H)<v<R(h)$.

Thus a trial passes precisely when it lies below every outgoing secant and above every incoming secant. At the origin $R=0$ and the outgoing test alone suffices among nonnegative trials. [The proof](ThermalDensitySharp.lean#L25) uses no limiting operation or completeness premise. Equality throughout means agreement on every contact.

## Scope

This identifies the radial coefficient for the recovered interval weight in units of the recovered quadrance. In particular the fourth power follows from the comparison. The proof supplies no angular measure, countably additive measure on the ball, microscopic count, or evolution in physical time. The [shell total test](SHELL-TOTALS.md) addresses the count question separately.
