# Which thermodynamic laws follow?

Start from [one positive entry and the two local return equalities](../polarization/RHPolarSelection.lean#L46). The conclusions hold at every recovered unit. Scalar equality means agreement of comparison rows. The words temperature, energy and entropy below refer to the specified measurements. Identifying them with physical quantities and showing which observations must occur in physical time remain open.

| Law | Result for the recovered measurements | What remains open |
| --- | --- | --- |
| First | The unique supporting slope of raw energy against raw entropy is the measured temperature. A separate combination of the paired readings is conserved. | Identifying a physical isolated system and the meanings of the conserved terms. |
| Second | The direct combined entropy intervals are strictly ordered along the retained observations. | Whether the datum requires this sequence as physical evolution. |
| Third | The normalized entropy has a unique zero endpoint. The direct interval approaches it as the measured temperature approaches zero. Every positive finite contact remains above zero. | Whether the retained sequence reaches every positive scalar tolerance, and the physical interpretation of this normalization. |

## What is complete within the datum?

The three statements above apply to the recovered measurements. Here is the shortest route to their scope.

1. The [shell comparison](ThermalExact.lean#L49) relates the two faces. [Projection counts](PROJECTION-COUNTS.md) and [calibration across resolutions](RESOLUTION.md) give an additive interval weight. At count radius squared $m$ there are $(1+m)^2$ ordered reports. Distinct reports can give the same output.
2. The [temperature test](ThermalOutputTotal.lean#L24) gives the strict threshold $2T<1$ for the measured response to have a least upper value. The paired readings obey $0<S\le T<1/2$ and $S+T=1/2$. The [energy and entropy measurements](ENERGY-TANGENT.md) recover this temperature as a slope.
3. [Growth](SATURATION.md) holds at every finite retained stage starting from the blank. Each stage adds a row. The collection of all reached rows is itself fixed. In the [closed example](ThermalReturnModel.lean#L24), a single fixed collection contains readings with strictly different temperatures and energies.
4. The [endpoint calculation](ENERGY-ENDPOINT.md) excludes a finite freeze. Under [paired evaluation](FINITE-RETURNS.md) a collection which comes back after finitely many steps already returns after one. This excludes a finite cycle through distinct collections under that operation.

The distinction in step 3 matters for interpreting the laws. A lower contact temperature is always available inside the fixed collection. Taking all paired outputs again leaves the collection unchanged. Availability alone cannot determine that a particular reading will occur next. The physical interpretation and a transition through a limiting state would need their own derivations.

## First law

There are two distinct questions here. The earlier paper asks about $dU=T\,dH$ along one equilibrium family. In the paired observations the two temperatures change in opposite directions. Their combined energy requires a separate calculation.

### Equilibrium slope

The [measured energy comparison](MEASURED-ENERGY.md) starts with two positive ratios of recovered counts $0<S<T<1/2$. The measured shell totals give an entropy change interval $[d+\ell,d+t]$. [Both endpoints recover the same energy change](ThermalPartitionJoint.lean#L26).

$$
\Delta U=T(d+\ell)=S(d+t).
$$

The [tangent theorem](ENERGY-TANGENT.md) extends the geometric comparison to every pair of measured scalar temperatures in the open interval $0<S<T<1/2$. Dividing the change in energy by the values in the direct raw entropy interval gives exactly $[S,T]$. Both temperatures can be taken as close as desired to an interior temperature. At each such temperature the only slope supporting all incoming and outgoing intervals agrees with it. This is the internal interval form of the equilibrium identity. No scalar logarithm or differentiability premise enters the proof.

### Paired observations

Now compare two retained observations. Write $T,S$ for the earlier outer and contact temperatures and $T',S'$ for the later ones. The outer side warms by exactly the amount the contact side cools. The capacities $H$ and $I$ are different. The [exchange calculation](ThermalMeasuredExchange.lean#L25) gives

$$
k=T'-T=S-S'>0,\qquad H>I>0,\qquad
\Delta(U_{\rm outer}+U_{\rm contact})=k(H-I)>0.
$$

This rules out the proposed sum as the conserved energy of an isolated system on these observations. [Changing from raw to normalized energy](ThermalCoupledEnergy.lean#L43) subtracts a constant from that sum and leaves the change intact.

There is a second way to compute this difference. At [each observation](ThermalObservationEnergy.lean#L24) write $m,p$ for the peak and contact squared radii and $Z_T,Z_S$ for their separately measured shell totals. The [two energy identities](ThermalEnergyDeficit.lean#L25) give $2U_{\rm outer}+3Z_T=2m$ and $2U_{\rm contact}+3Z_S=2p$. Adding at each end of a transition and subtracting gives

$$
\Delta(U_{\rm outer}+U_{\rm contact})
=\Delta(m+p)-\tfrac32\Delta(Z_T+Z_S).
$$

This expresses the change using geometric and shell measurements alone. It is an algebraic consequence of the two Lean identities. Calling either term heat or work would still need justification from what the cells exchange.

A [second comparison](SPREAD-BALANCE.md) does give a conserved quantity. At each positive observation let $u,v$ be the first spreads of the outer and contact shells and let $G$ be the product of the second form diagonals. Then

$$
E=u U_{\rm outer}+v U_{\rm contact},\qquad 2E+G=4 .
$$

The weights are recovered independently from single and paired projection counts. All weights summing to one and returning one on the two first squared radii give this same $E$. At any two different positive stages, $G$ increases by twice the decrease of $E$. With the measured coefficient of $G$ held at one, this fixes both the coefficient of $E$ and the constant. Uniqueness refers to this class of combinations. Identifying it as the energy of an isolated physical system remains open.

## Second law

Read the two measured cells for the outer shell and the two for its nearest contact together. At an earlier peak of squared radius $m$ let $A$ be the sum of the four squared radii. The [four direct cells](ThermalCoupledBand.lean#L38) give the normalized entropy interval $[A+5/3,2A]$. The actual compact diagonal $d=(1+m)^3$ separates it from the later direct interval. For every positive continuation with peak $n$ and sum $A'$ the [strict comparison](ThermalCoupledReturn.lean#L28) is

$$
2A<d<d^2\le n<A'+5/3.
$$

For example, the first interval is $[14/3,6]$, the diagonal is $8$ and the next peak has squared radius $64$. The argument uses which rows survive evaluation. Simply increasing a count can give overlapping intervals. Enlarging the intervals can also destroy strict separation. See [the interval comparison](COUPLED-ENTROPY.md) and [the recovery by replacing cells](CELL-REPLACEMENT.md), which yields the same succession after a shift in the index.

## Third law

The [cold entropy theorem](ThermalColdLaw.lean#L26) distinguishes a statement about temperatures from one about the temperatures visited by a sequence. The earlier [count precision result](ThermalEntropyCold.lean#L24) already gives a small interval at sufficiently cold count ratios. We can ask the first question for **every positive scalar tolerance**, even without knowing that counts exceed every scalar.

The [energy precision test](RETURN-PRECISION.md) also applies to returning collections with no largest shell. Exactly one such collection resolves all positive scalar gains. In that collection the weighted energy excess and the upper endpoint of a direct cold entropy interval can be made jointly small. Whether all those precisions are attained by the finite observations generated from the unit remains open.

### What is the entropy at zero?

The measurement at the origin has temperature zero. At [every presentation of that temperature](ThermalColdEndpoint.lean#L25) the squared radii $p,q$ and their sum $A$ vanish, while the product of the two form diagonals is $N=1$. The normalized [entropy intervals](ThermalPrecision.lean#L44) include $[0,0]$. All of them contain zero, so the only row belonging to all of them is zero. This conclusion uses the recovered origin and the interval tests. It requires no chosen additive constant or completed real logarithm.

### What happens arbitrarily close to zero?

For any positive first squared radius $p$, the [two measured shells](ThermalScalarModes.lean#L21) realize

$$
T=\frac{p}{2(1+p)},\qquad q=\frac{2p}{3+p},\qquad A=p+q.
$$

The first quadrance is $2T$ and the second is $4T/3$. Join their two radial intervals and translate by $A$. The [resulting interval](ThermalColdInterval.lean#L21) and [comparison with the radius](ThermalColdScale.lean#L32) give

$$
[L,U]=[A+2T+4T/3,\,2A],\qquad 0<T<p<L\le U<4p .
$$

Given any positive tolerance $\delta$, take $p_0=\delta/4$. The corresponding measured temperature is

$$
T_0=\frac{\delta}{8+2\delta}>0 .
$$

[Every measurement](ThermalColdControl.lean#L28) with $0<T\le T_0$ has $p\le p_0$, hence its entire direct entropy interval lies strictly inside $(0,\delta)$. Any scalar passing all the tests must lie in this interval. This proves approach to the unique zero endpoint in the interval description. It does not assume a scalar passing all tests exists at every positive temperature. Other, widened intervals have to overlap the direct one, so their upper endpoints need not shrink.

### What can an actual contact reach?

A [contact measurement](ThermalColdReading.lean#L26) takes a retained collection, a nearest contact, a maximal fit and its two measured cells. Every positive stage admits such a measurement. Every such fit has first squared radius $p=1/m$ where the peak $m$ is a count at least as large as the stage $n$. This forces strictly positive temperature at every positive finite stage.

For any positive recovered count $g$, [all stages from $4g+1$ onward](ThermalColdTail.lean#L24) satisfy

$$
0<T<p<L\le U<1/g.
$$

Reaching a small upper endpoint at some positive stage for **each positive scalar** gain $g$ is [equivalent to counts exceeding every positive scalar](ThermalColdEntropyTest.lean#L24). Even allowing any entropy interval at that stage gives the same test. Its upper endpoint exceeds $p=1/m$, so $gU<1$ forces $m>g$. Conversely any count above $g$ supplies a sufficient stage by the preceding result. Cofinality is left as a conclusion to investigate.

The [closed example](ThermalColdLawModel.lean#L24) exhibits the zero point, the threshold $T_0=1/10$ for $\delta=1$ and a positive contact at stage five with entropy below one, all at the same unit. [Rational tests](test_thermal.py#L2022) check the formulas at a range of scales. Existence of a zero measurement and its unattainability at positive finite contacts are compatible. Neither forces a freeze or a restart.

### How is the cold limit tied to the first law?

Let $x=E-1/2$ for the weighted energy and $P=(2T)(2S)$ for the outer and contact temperatures. The [joint theorem](ENERGY-ENDPOINT.md) gives

$$
(3+4P)x=6P,\qquad 2T+2S=1,\qquad 0<2S\le 2T<1 .
$$

The zero-gap equation and the sum allow either orientation. The weak order $S\le T$ selects $(T,S)=(1/2,0)$. No positive finite observation attains it. For every positive count $a$, from stage $6a$ onward the energy gap and the upper endpoint of the direct cold entropy interval are both below $1/a$ on the same reading. The corresponding statement for arbitrary positive scalars is equivalent to cofinality of the counts. The proof does not provide a reset rule.
