# Counting projection readings on a shell

On the unit shell a projection can give two recovered counts, $0$ and $1$. An ordered pair of inputs therefore gives four possible pairs of count readings. Which pairs can produce the next peak?

| First reading | Second reading | Can the matched cell emit the next peak? |
| --- | --- | --- |
| $0$ | $0$ | Yes |
| $0$ | $1$ | No |
| $1$ | $0$ | No |
| $1$ | $1$ | Yes |

Both diagonal reports can produce the **same** output, $8$. The next peak has squared radius $64$. This example separates counting reports from counting output rows.

For instance, on the partner sphere take $u$ along one axis with squared length $1/2$. Feeding the pair $(u,u)$ gives $(1-1/2)^{-3}=8$. Feeding $(u,-u)$ gives $(1+1/2)^{-3}=8/27$. Both pairs have the same two projection readings. The [exact test on the signed axes](test_thermal.py#L1646) checks all sixteen ordered pairs. A projection reading of zero here means the point is perpendicular to the chosen unit. A blank row is a much stronger condition.

The [projection theorem](ThermalCensusReturn.lean#L26) and [weight theorem](ThermalCensusWeight.lean#L27) both start at the unchanged [selection datum](../polarization/RHPolarSelection.lean#L46). They apply at every recovered unit. Equality of readings means agreement on every comparison. The [first](ThermalCensusModel.lean#L24) and [second](ThermalCensusWeightModel.lean#L24) closed examples use the existing field construction. The general arguments do not use its natural numbers.

## What is counted?

Fix a unit $e$. On the shell of squared radius $m$, read the squared magnitude of the projection onto $e$,
$$
 a=\left|\langle x,e\rangle\right|^2,\qquad \langle x,x\rangle=m .
$$
[The definition](ThermalShellProjection.lean#L25) uses only the recovered pairing. The Gram comparison gives $0\le a\le m$. Conversely, take self-adjoint square roots of $a$ and $m-a$. The two perpendicular directions give a point with these components. Thus [every value in this interval occurs](ThermalShellProjection.lean#L29), including both endpoints.

Ask which of these readings belong to the already recovered counts. At a count radius $m$, one slot has exactly the readings $0,\ldots,m$. For an ordered pair of slots let the points vary independently. Put $h=1+m$. The index $ha+b$ identifies the two readings up to row agreement. [Division with remainder](../RHRound.lean#L18) and [the index comparison](ThermalProjectionIndex.lean#L45) show that these are exactly the count indices below $h^2$. They give the [band cells](../RHBandGrid.lean#L19) with complements $m-a,m-b$. The [grid proof](ThermalProjectionGrid.lean#L28) makes no assumption that a row has just one name.

The [two counts](ThermalProjectionCensus.lean#L23) are defined as the endpoints of the two index ranges. Their [unique values](ThermalProjectionCensus.lean#L45) are the measured form diagonal and the product of the kernel diagonal with spread,
$$
h=1+m,\qquad C=h^2,\qquad D=hC.
$$
The [unit partition](UNIT-PARTITION.md) recovers this grid directly from two perpendicular comparisons, starting with the full range of readings. Other readings are detectable by the peak test even though they cannot enter this partition.

## Which cells are actually evaluated?

At a positive retained stage the compact inputs are scalar labels. Among those at the peak, the projection reading is always $m$. The complete count is visible on the **partner** side. The matched sphere has squared radius $q=m/(1+m)$ and spread $t=1/(1+m)$. A projection of size $a$ on the compact shell corresponds to size $ta$ on the open sphere. The [range comparison](ThermalPartnerProjection.lean#L30) works in both directions, using $ht=1$. The [cell theorem](ThermalPartnerProjection.lean#L53) realizes every ordered report by actual matched inputs to the partner table, with an output in the next collection.

The peak test gives more information. A cell emitting the next peak must have the same input row in both slots, by the [diagonal equality case](ThermalRetainedPeak.lean#L39). This forces equal projections. Conversely, for equal readings use a single matching point twice. [Its diagonal](ThermalCensusCollision.lean#L24) is the peak. Thus [exactly the diagonal reports](ThermalCensusCollision.lean#L40) admit that output. There are $h$ of them among $C$ reports. This is an existence statement for each report. Equal projections do not require the original points to agree.

At the nearest contact let $S$ be the fitted ratio. If $m'$ is the next retained peak's squared radius, the [two further measurements](ThermalCensusCooling.lean#L26) give
$$
t=2S,\qquad C(2S)^2=1,\qquad C^3=m'.
$$
Either test recovers $C$ uniquely. For the cube test uniqueness is among self-adjoint candidates. For example $m=1$ gives $C=4$, $S=1/4$ and $m'=64$. Then $C=4225$ and $S=1/130$ at $m=64$.

### Reading the two ratios as fractions of possible reports

Fix any first count reading. There are $h$ possible second readings up to row agreement. Exactly one of them can give the next peak. Each of the $h$ first readings therefore has one match and $m$ mismatches. The [same theorem](ThermalCensusReturn.lean#L26) gives $h(2S)=1$ and $2T+2S=1$. In ordinary fraction notation this means
$$
 \frac{\text{reports that can give the peak}}{\text{all reports}}
 =\frac{h}{h^2}=2S,\qquad
 \frac{\text{reports that cannot give the peak}}{\text{all reports}}
 =\frac{mh}{h^2}=2T.
$$
Both fractions are $1/2$ at $m=1$. At $m=64$ there are $65$ matches and $4160$ mismatches among $4225$ reports. The contact fraction is $1/65$. This is a direct consequence of the peak criterion and the two equations for the ratios. It does not assign probabilities to inputs.

## Which interval corresponds to one count?

Let $A,F$ be the cumulative upper and lower measurements [before weighting by the amplitude](README.md#before-applying-the-amplitude), and let $J$ be the partner curvature reading. We have $F+3A=J$, $1+2F=C$ and $J=mC$. At squared radius $m+1$, subtract the earlier readings to obtain
$$
\Delta J=h+3C,\qquad
\Delta F=h+\tfrac12,\qquad
W=\Delta A=C-\tfrac16.
$$
The [two shifts](ThermalCountShift.lean#L24) come from the two channel coefficients. Each raw increment lies strictly between consecutive counts at a count radius. In particular the interval weight alone is not a count.

There are three converse tests, also valid at nonnegative radii outside the counts.

* Given the curvature difference at a unit step, require $x\ge0$, $y=x^2$ and $x+3y=\Delta J$. [Strict increase](ThermalCurveStep.lean#L68) forces $x=h$ and $y=C$. Dropping nonnegativity would allow $x=-h-1/3$.
* Given $h,C$ at the starting point, vary the other squared radius $n$. The [curvature test](ThermalShellStepCounts.lean#L63) gives $J(n)-J(m)=h+3C$ exactly when $n=h$.
* The [interval test](ThermalCensusUnit.lean#L42) gives $W(m,n)+1/6=C$ exactly when $n=h$. It uses the positive measured weight between unequal endpoints to separate their cumulative readings.

Here a unit step advances **squared radius** by one. A retained evaluation instead advances the peak to $C^3$. The two comparisons answer different questions.

## A second way to read the displacement

Use the [direct entropy interval of the four measured shells](COUPLED-ENTROPY.md). If its endpoints are $A_*+H$ and $2A_*$, the four quadrances give $H=5/3$. Write $2\alpha=1$, $3\beta=\alpha$. The [entropy calculation](ThermalCensusEntropy.lean#L24) gives $2\beta+H=2$. The [comparison](ThermalCensusEntropy.lean#L45) can therefore omit the correction entirely,
$$
 W+\beta=C\quad\Longleftrightarrow\quad 2W+2=2C+H.
$$
This uses the particular direct interval supplied at each reciprocal pair of radii. Refining an entropy interval changes its endpoints.

## What the preceding shells contribute

The [accumulation rule](ThermalProjectionTotals.lean#L23) adds the two counts over **all count radii below** $m$, starting at zero. It contains neither a formula for the counts nor an interval weight. If the totals are $I$ for singles and $P$ for pairs, [one endpoint measurement](ThermalCensusEndpoint.lean#L24) recovers both,
$$
 I+\frac m2=F(m),\qquad A(m)+\frac m6=P,\qquad
 \boxed{I+3P=J(m)}.
$$
The two displacements cancel exactly. In ordinary finite sum notation $I=\sum_{k=1}^m k$ and $P=\sum_{k=1}^m k^2$.

| Squared radius $m$ | Single readings $h$ | Ordered reports $C$ | Preceding singles $I$ | Preceding pairs $P$ | Curvature $J$ |
| --- | --- | --- | --- | --- | --- |
| $0$ | $1$ | $1$ | $0$ | $0$ | $0$ |
| $1$ | $2$ | $4$ | $1$ | $1$ | $4$ |
| $2$ | $3$ | $9$ | $3$ | $5$ | $18$ |
| $64$ | $65$ | $4225$ | $2080$ | $89440$ | $270400$ |

This yields an exact count of distinguishable reports for a specified projection observation and connects it to the measured radial weight. Whether that observation exhausts the physical distinctions required for thermodynamic multiplicity remains open. In particular no uniform probability over reports, physical evolution or reset has been introduced.
