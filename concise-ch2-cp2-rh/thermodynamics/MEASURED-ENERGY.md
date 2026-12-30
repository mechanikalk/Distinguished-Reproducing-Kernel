# A finite energy law for the measured shell totals

The [partition theorem](ThermalPartitionReturn.lean#L26) links three previously separate measurements. They are the least upper values of emitted differences, the two endpoints of a measured entropy change and the finite change in energy. The [exchange theorem](ThermalExchangeReturn.lean#L26) applies the same law twice to the two sides of an actual observation. Both theorems have the locked input of selection. Neither requires an independently supplied measure, scalar logarithm, temperature, derivative or evolution.

## The factor in the entropy change

For a pair of positive recovered counts $a,b$, let $aT=b$. Use the [measured total](TOTAL-CUTOFF.md) $Z_T$ when $2b<a$. This is a least upper value on the emitted cells. The earlier cutoff theorem determines the range of finiteness. Take two such ratios $0<S<T<1/2$ and write $h=T-S$.

Let $x,w$ be the two form diagonals at $T$, and $y,z$ their counterparts at $S$. Write $A=x+w-2$, $B=y+z-2$. The corresponding raw energy readings are $U_T=T(2+A)$ and $U_S=S(2+B)$. The [measured calibration](ThermalPartitionSample.lean#L25) gives

$$
6Z_T=(x-1)(w-1),\qquad 6Z_S=(y-1)(z-1).
$$

This calibration uses the actual least upper values. Independently, compare the recovered quadrances of the two modes at the two ratios. The first quadrances are $2T$ and $2S$. The second are $4T/3$ and $4S/3$. Both therefore rescale by the same $C=T/S$. Multiplying a form diagonal by its quadrance gives its squared radius. Hence

$$
x-1=C\frac{x}{y}(y-1),\qquad
w-1=C\frac{w}{z}(z-1).
$$

These are the two restored factors that appeared in the [raw energy calculation](README.md#raw-and-normalized-readings). Their product is now [identified independently](ThermalPartitionProduct.lean#L24).

$$
\boxed{Y=C^2\frac{xw}{yz},\qquad Y Z_S=Z_T.}
$$

The factor $C^2$ matters. The quotient of the form products alone does not give the quotient of measured totals at distinct temperatures.

## The same interval supplies both laws

For the two restored factors $f=Cx/y$ and $g=Cw/z$, take the [radial interval](README.md#adding-the-product-reading) of their product. Write $\ell$ for the sum of their quadrances and $t$ for the sum of their squared radii. In ordinary notation,

$$
\ell=(1-1/f)+(1-1/g),\qquad t=(f-1)+(g-1).
$$

The measured displacement is $d=A-B$ and the energy change is $J=U_T-U_S>0$. The [joint calculation](ThermalPartitionJoint.lean#L26) gives

$$
\begin{aligned}
TS\ell&=hU_S, & TSt&=hU_T,\\
T(d+\ell)&=J, & S(d+t)&=J.
\end{aligned}
$$

The first line relates the partition interval to the two original energies. In particular the inverse-temperature step is $1/S-1/T=h/(TS)$. Dividing the two readings by that step gives exactly $U_S$ and $U_T$. The second line identifies the endpoints of an entropy interval for the change with exactly $J/T$ and $J/S$. Both lines use the same measured quotient $Y$.

The [width](ThermalPartitionSecant.lean#L52) and the [independent heat-capacity calculation](ThermalPartitionCapacity.lean#L23) meet in

$$
\boxed{TS(t-\ell)=hJ=h^2(xy+wz).}
$$

The finite heat capacity here means the energy change per temperature step. It is positive and equals the sum of the two crossed products $xy+wz$. Translation by $d$ preserves the width. These equations concern the displayed two-factor interval. More general subdivisions give overlapping enclosures. Nothing in this result treats an endpoint as a completed scalar logarithm.

### A closed example

The [closed witness](ThermalPartitionModel.lean#L23) uses count pairs $(3,1)$ and $(4,1)$. Their readings in ordinary fractions are

| Quantity | Warmer | Cooler |
| --- | ---: | ---: |
| Temperature ratio | $1/3$ | $1/4$ |
| Form diagonals | $3,9/5$ | $2,3/2$ |
| Shell total | $4/15$ | $1/12$ |
| Raw energy | $8/5$ | $7/8$ |

The form quotient is $9/5$. The measured quotient is $16/5$. The radial interval is $[7/8,8/5]$, the translated entropy interval is $[87/40,29/10]$ and the change in energy is $29/40$. The two endpoint readings each recover this change. The heat capacity is $87/10$. Here $TS=h$ happens to hold. [Exact tests](test_thermal.py#L1414) include pairs where the two values differ.

## The two changes in one observation

For an earlier observation write $T,S$ for the outer and contact ratios. Write $T',S'$ for the later ratios. A shell with maximum squared radius $m$ supplies both count ratios from a single denominator $a=2(1+m)$, with $aT=m$ and $aS=1$. [Both totals](ThermalObservationTotals.lean#L25) are measured at these very counts. The later observation supplies its own pair in the same way.

The outer ratio rises, while the contact ratio falls. Since each pair sums to $1/2$, there is only one step size

$$
k=T'-T=S-S'>0.
$$

Write $D,C$ for the earlier outer and contact energy contributions, $F,G$ for the later contributions and $V=D+C$, $V'=F+G$ for their totals. Apply the finite law once from $T$ to $T'$ and once from $S'$ to $S$. The relevant partition factors are $Z_{T'}/Z_T$ and $Z_S/Z_{S'}$. Each entropy interval is oriented from cooler to warmer.

The [two changes](ThermalMeasuredExchange.lean#L25) satisfy

$$
J=F-D=kH,\qquad R=C-G=kI,\qquad V'-V=J-R>0.
$$

Here $H$ and $I$ are the two finite heat capacities. Strict growth of the combined raw energy was proved independently from the coupled modes. [Cancellation](ThermalChannelGain.lean#L53) now gives $H>I>0$. Thus equal and opposite temperature steps cannot yield equal energy changes on this observation.

The result holds between any two strictly ordered retained observations. The proof also supplies such a comparison at **every cell replacement starting from the unit** by [recovering the two collections](CELL-REPLACEMENT.md) from their actual outputs. A [second closed witness](ThermalExchangeModel.lean#L23) realizes both opposed changes on the first step. [Exact checks](test_thermal.py#L1448) also compare nonconsecutive stages.

## How much remains on the contact side?

For a positive fitted ratio $T$, write $r=x-1$ for the first squared radius. Combining the two measured modes with the total gives an [exact identity](ThermalEnergyDeficit.lean#L25).

$$
2U_T+3Z_T=2r,\qquad r/2<U_T<r .
$$

To see the cancellation, put $Y=(x-1)/3$ and $B=(w-1)/2$. The two form diagonals give $Y=B+Z_T$. The raw energy satisfies $2U_T=3(Y+B)$. Substitution gives the identity. Both $B$ and $Z_T$ are strictly positive at a positive ratio below the cutoff.

At a [paired observation](ThermalObservationEnergy.lean#L24) with largest squared radius $m$, the two first radii are $m$ and $p$ with $mp=1$. Thus
$$
2D+3Z_T=2m,\qquad 2C+3Z_S=2p,\qquad
\frac{1}{2m}<C<\frac{1}{m}.
$$

At every positive retained count $i$ the reading exists and $i\leq m$. For any positive recovered count $g$, **every observation at $i\geq g$ satisfies $0<gC<1$**. The [public result](ThermalEnergyPrecision.lean#L25) supplies this for every unit from the locked datum. There is a [closed first observation](ThermalEnergyPrecisionModel.lean#L23) and an [exact arithmetic check](test_thermal.py#L1544).

This identifies a precise sense of cooling. The contact energy falls below every prescribed reciprocal count and stays strictly positive at every finite observation. A conclusion about all positive scalar tolerances would also need to cover scalars smaller than every reciprocal count. No assertion about that coverage enters the proof. The [converse through energy and fixed collections](FINITE-RETURNS.md) gives an exact test for the stronger conclusion.

## Scope of the physical interpretation

The earlier thermodynamics paper motivated comparing changes in the partition function, entropy and energy. The calculation here uses finite divisions of measured shells. The threshold $1/2$ is the boundary of finiteness for the specified totals. The contact ratio remains positive at each finite stage. A conserved energy cannot be identified with the sum $V$ on this sequence. Identifying a physical state measure, a physically required sequence, a freezing transition or a reset would require further consequences of the datum.
