# Which quadrances pass directly from no blank to several?

Starting from the blank, retain all the point rows already observed and add the outputs of both matched tables at each evaluation. Consider any positive stage and the next one. **The quadrances that pass directly from no blank to two or more distinct blank rows are exactly the proper weighted means of the two peak spreads.** None of these quadrances has a single blank at any stage of this iteration.

The [general theorem](ThermalPassageReturn.lean#L26) has the input of [polar_select](../polarization/RHPolarSelection.lean#L46). Its [closed example](ThermalPassageModel.lean#L23) realizes the comparison at the first positive stage. As in [the blank-row calculation](BLANK-ROWS.md), the count of blanks concerns the distinguishable rows on a shell against the collection.

## Where the endpoints and the count come from

Let $y$ attain the largest squared radius $m$ at the current stage. The compact output $z=K(y,y)$ is also a matched partner output. Its squared radius $j$ is the next maximum. The [two peaks](ThermalRetainedPeak.lean#L39) give the following ordinary scalar description.

| Reading | Current peak | Next peak |
| --- | --- | --- |
| Squared radius | $m$ | $j=(1+m)^6$ |
| Form diagonal | $h=1+m$ | $k=1+j$ |
| Spread | $t=1/h$ | $s=1/k$ |

In particular $h<k$ and $s<t$. The [single blank occurs at the peak spread](ThermalPeakWindow.lean#L24). If doubling a trial ratio $S$ gives the quadrance with a single blank, then $2S=t$. Writing the ratio in the recovered unit as $aS=1$ [determines the count](ThermalBlankCounts.lean#L24) exactly,

$$
a=2h=2(1+m)>2.
$$

This gives an instance of the interval measurement with counts $(a,1)$ inside the finite-total range. The test singles out the contact ratio. Identifying it as a physical temperature remains open.

## A mixture, a strict interval and a change of observations

For any proposed quadrance $q$ the [passage theorem](ThermalBlankPassage.lean#L24) proves three equivalent statements.

1. $q=u t+v s$ with $u,v>0$ and $u+v=1$.
2. $s<q<t$.
3. No row gives a blank at $q$ against the old collection, and at least two distinguishable rows give blanks against the next one.

The [fractions are unique](ThermalSpreadMean.lean#L30). They are $(q-s)/(t-s)$ and $(t-q)/(t-s)$. Every such $q$ is realized on a shell. The endpoint $t$ has a single blank at the old stage. The endpoint $s$ has a single blank at the next one.

Why can the intermediate values never have a single blank elsewhere? Compare two iterations with the same start. Every stage is contained in the old collection or contains its successor. The [proof by iteration](ThermalRetentionAdjacent.lean#L25) uses only the order of containment under retention. A smaller collection still gives no blank at $q$. A larger one retains the two distinguishable witnesses. This argument covers every recovered count.

## Why the two averages cannot come from one shell

On each shell the diagonal times the spread is one. Take the same unit fractions in both readings. The [exact identity](ThermalMixedReciprocals.lean#L35) is

$$
H=u h+v k,\qquad U=u t+v s,\qquad
HU=1+uv(k-h)(t-s).
$$

The extra term is strictly positive on a proper mixture. Thus $U$ is a realizable quadrance while [no single point](ThermalMixedReadings.lean#L39) has form diagonal $H$ and spread $U$ together. This distinction already follows from the reciprocal measurements, independently of the blank test.

## Where the mass fractions enter

The [interval construction](ThermalObservedCut.lean#L37) works on every strictly ordered triple of radii. It recovers [the two factor shells](ThermalCutFactor.lean#L24) and uses [the specified endpoints themselves](ThermalCutAt.lean#L31). Equal compact diagonals give the [same repeated measurements](ThermalStepAtDiagonal.lean#L38) even when the point rows differ.

Apply this at the origin and the two peaks $y,z$. All three points remain in every subsequent retained collection. The [common measurement](ThermalContactCut.lean#L57) gives positive increments on both intervals. Divide them by their total to obtain $u,v$. Their weighted spread lies in the strict interval above, so the passage occurs on these actual mass fractions.

[Forgetting the boundary](FORGETTING-A-CUT.md) preserves the total and gives a strict entropy comparison. It transfers a positive fraction $\delta$ outward. Reading each interval at its outer endpoint gives [two simultaneous changes](ThermalEndpointMoments.lean#L37),

$$
H_{\rm pooled}-H=\delta(k-h),\qquad
U-U_{\rm pooled}=\delta(t-s).
$$

Either moment together with the total [recovers the two fractions](ThermalCutMoment.lean#L45). Consequently the combined report cannot preserve either moment. The moment is a test one can make on these two endpoint readings. No physical conservation law for that test is assumed or proved.

## First evaluation

The old and new peak squared radii are $1$ and $64$, giving the form diagonals $1,2,65$ starting at the origin. The count pair is $(4,1)$. The open interval is $(1/65,1/2)$. For instance, equal fractions give $U=67/260$ and $HU-1=3969/520$.

The measured fractions need no equal-weight convention. On these intervals the first fraction computed from the [weighted increments](FORGETTING-A-CUT.md#an-exact-example) is $196356875/285605888$. The common-density report changes it to $5/536576$. Both spread means lie strictly inside the same interval. The [numerical examples](test_thermal.py#L924) use exact rational arithmetic. Lean proves the general statements on recovered rows.

The result describes a discrete change of observations. It supplies no physical clock, irreversible erasure, energy reset or finite freeze.
