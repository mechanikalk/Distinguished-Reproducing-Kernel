# Which measured ratios fit after each evaluation?

The [general Lean theorem](ThermalRetainedModes.lean#L27) starts with the [locked return datum](../polarization/RHPolarSelection.lean#L46). It joins three measurements that were previously separate.

* The [retained collection](README.md#what-changes-when-every-cell-is-retained) has a largest squared radius $m$.
* The [two modes](README.md#the-two-modes-are-measured-shells) at ratio $T$ have measured squared radii $p,q$.
* The [amplitude test](README.md#the-exact-threshold) asks whether the response decays for every gain on sufficiently large shells.

[ModesWithin](ThermalModeMaximum.lean#L23) asks whether both measured radii are at most $m$. This compares sizes. It leaves open whether specific representatives of those modes occur in the collection. [PeakRatio](ThermalPeakModes.lean#L23) asks for a greatest ratio among the pairs that fit. Neither test specifies which mode is larger or what the greatest ratio should be.

## The finite maximum

For every positive recovered count $m$, a greatest fitting ratio exists and is unique as a scalar row. Denote it by $T_m$. The [construction](ThermalPeakModes.lean#L37) gives

$$
2T_m + t_m=1,\qquad (1+m)t_m=1,\qquad t_m>0.
$$

In particular $T_m=m/[2(1+m)]$. Here is how both modes enter. The quadrances are $Q_1=2T$ and $3Q_2=2Q_1$. The measured [order of the quadrances](ThermalModeRadius.lean#L38) agrees in both directions with the order of the squared radii. Therefore $q<p$ at a positive ratio. The first radius also has exactly the same order as the ratio. Choose counts $a=2(1+m)$ and $b=m$ as a witness. The measured first spread satisfies $(1+m)t=1$, forcing $p=m$. [Comparing all pairs](ThermalModeMaximum.lean#L58) proves maximality. The ratio is unique even when several count pairs represent it.

The following values are ordinary arithmetic translations. The two squared radii at the maximum are $m$ and $2m/(m+3)$.

| Evaluations from the blank | Largest squared radius $m$ | Ratio $T_m$ | Second squared radius | Spread $1-2T_m$ |
|---|---|---|---|---|
| 1 | $1$ | $1/4$ | $1/2$ | $1/2$ |
| 2 | $64$ | $32/65$ | $128/67$ | $1/65$ |
| 3 | $65^6$ | $65^6/[2(1+65^6)]$ | $2\cdot65^6/(65^6+3)$ | $1/(1+65^6)$ |

## The finite test for decay

Take any two positive counts $a,b$. Start with the blank and retain all cell outputs for $a$ evaluations. Let $m$ be the resulting largest squared radius. With $S=b/a$ the [threshold theorem](ThermalPeakThreshold.lean#L24) gives

$$
\mathrm{AmplitudeDecay}(a,b)
\iff 2b<a
\iff \mathrm{ModesWithin}(m,S)
\iff S<T_m .
$$

For the geometric implication, let $x=1+p$ and let $t$ be the first spread. Then $xt=1$ and $2b+at=a$. Since $at>0$, any measured realization forces $2b<a$. Conversely the [count measurements](ThermalModeRecord.lean#L24) produce both modes whenever $2b<a$. The positive count $a-2b$ is at least one. Since $x(a-2b)=a$, this yields $q<p<x\le a\le m$. This last step explains the strict comparison with $T_m$ despite the two weak inequalities in the definition of fitting. The [geometric argument](ThermalModeRange.lean#L23) itself uses no amplitude decay test.

Count $a$ suffices for this test. It need not be the first one at which a given pair fits. A count names both the denominator in this comparison and how often to repeat the observation. No premise prescribes a duration or a temperature at that count.

## Precision and growth

After $n>0$ evaluations, $m\ge n$, so $n(1-2T_m)<1$. Every positive count resolution is reached. The gap stays positive at every finite stage. The [full scalar test](ThermalPeakCofinal.lean#L23) is sharper. The gap can be made smaller than $1/g$ for every positive scalar $g$ exactly when for each positive scalar there is a larger recovered count. Indeed $g t_m<1$ is [equivalent](ThermalPeakSpread.lean#L43) to $g<1+m$, and $1+m$ is a count. No Archimedean property is assumed.

The [continuation theorem](ThermalLaterPeak.lean#L26) treats every positive number of further evaluations. It proves that the concatenation is the original iteration at the sum of the counts. It gives three comparisons.

1. **Fixed measurement.** The intervening [unweighted radial interval](ThermalPeakWeight.lean#L23) has a unique positive weight. At any fixed positive counts with $a>2b$, [both weighted cumulative readings](ThermalWeightGrowth.lean#L25) grow strictly with squared radius. The [quotient shell](ThermalWeightQuotient.lean#L24) takes the actual inner readings to the actual outer readings by multiplication. Its two positive losses give the transported increments $R A'+V F'$ and $S F'$, where $R,S>0$ and $V\ge0$.
2. **Range of measurements.** All earlier fitting ratios still fit. The new maximum is strictly larger and could not fit at the previous radius.
3. **Comparison at the two maxima.** Both the normalized and the raw energy increase strictly. The [same pair of geometries](ThermalPeakLaws.lean#L24) has entropy intervals with the earlier upper endpoint strictly below the later lower endpoint. For arbitrary subdivisions, the earlier lower endpoint is strictly below the later upper endpoint. This second statement allows overlap.

The [closed example](ThermalRetainedModesModel.lean#L24) realizes the comparison on two successive evaluations. Its model comes from `polar_closed`. The general proof uses the recovered counts throughout.

The distinction between the last two comparisons matters for physical interpretation. The range widens, and its greatest element rises toward one half. A previous lower ratio remains available. The datum has yet to identify a physical state with the greatest fitting ratio or physical time with retention. No claim of cooling, a finite freeze or a reset follows from these comparisons alone.
