# What survives a change of resolution?

The first two positive retained peaks have squared radii $1$ and $64$. Their [partitions](UNIT-PARTITION.md) divide the unit into $2$ and $65$ equal pieces. The second measurement misses the midpoint. To preserve every cut of both with one measured partition takes at least $130$ pieces. Reading the two endpoints at this common resolution gives the same interval weight as reading each one separately.

Four results start at the unchanged [return datum](../polarization/RHPolarSelection.lean#L46).

* The [calibration theorem](ThermalTallyReturn.lean#L22) determines the two corrections to the counts. It then identifies the weight between **arbitrary** measured shells.
* The [resolution theorem](ThermalResolutionReturn.lean#L23) identifies exactly which shells admit a complete refinement and proves that every such refinement returns the same readings.
* The [consecutive peak theorem](ThermalMergeReturn.lean#L24) constructs the least common refinement and measures the interval on it.
* The [four cell theorem](ThermalFourReturn.lean#L23) finds the least measured grid for the four thermodynamic quadrances using the two contact readings alone.

All equalities compare rows. The results apply at every recovered unit. The algebra below uses scalar notation for the recovered operations.

## How do the counts fix the weight?

Write $h=1+m$ for the form diagonal at squared radius $m$. The three measured coefficients are $D=h^3$, $C=h^2$, $J=D-C$. When $m$ is a count, accumulate the sizes of the single and ordered pair report ranges on the shells before $m$. Call the totals $T_h,U_h$. The [tally](ThermalPartitionTally.lean#L23) requires the perpendicular partition to realize the range at each step. [Every term of the census](ThermalPartitionTally.lean#L34) passes that test.

| Form diagonal | Shells included, by squared radius | Single readings | Ordered pairs |
| --- | --- | --- | --- |
| $2$ | $0$ | $1$ | $1$ |
| $4$ | $0,1,2$ | $1+2+3=6$ | $1+4+9=14$ |

Call the two cumulative measurements $A,F$, in upper and lower channel order. At the first positive shell, write $F_2=1+\alpha$ and $A_2+\beta=1$. This merely names the discrepancies. Now ask whether the discrepancies per shell at this reference and its product with itself agree.

The product has form diagonal $4$. [Composition](ThermalLossProduct.lean#L57) at $h=2$ transports the lower reading by $4$, the upper by $8$, and adds $4$ copies of the lower reading to the upper one. The [comparison](ThermalScaleAnchor.lean#L21) therefore reads

$$
 5F_2=6+3\alpha,\qquad
 9A_2+4F_2+3\beta=14.
$$

The first equation gives $2F_2=3$. The second gives $6A_2+4F_2=11$. Hence

$$
 F_2=\tfrac32,\qquad A_2=\tfrac56,\qquad
 \alpha=\tfrac12,\qquad \beta=\tfrac16.
$$

The [uniqueness proof](ThermalScaleAnchor.lean#L52) uses neither prescribed corrections nor the earlier weight formula. It even allows trials without sign restrictions. The [existence proof](ThermalScaleUnit.lean#L43) is separate. It proves that the measurements recovered from both faces actually pass this test for every representative of the two tallies. The comparison of discrepancies is thus a theorem about the measurements. No uniform error law is added to the datum. The [closed example](ThermalTallyModel.lean#L22) rejects setting either discrepancy to zero.

## Why does this work away from count shells?

At any measured $h$, compose a trial pair $G,N$ with the reference in [both orders](ThermalScaleCommute.lean#L22). Equality of the two outputs gives

$$
 F_2+4N=N+C F_2,\qquad
 A_2+8G+4N=G+D A_2+J F_2 .
$$

The first equation determines $N$. This fixes the transfer into the second equation, which determines $G$. [Cancellation](ThermalScaleCommute.lean#L75) needs only that the two reference coefficients differ from one. Composition by itself would still allow a common rescaling of all readings. The count comparison fixes the reference.

The [resulting pair](ThermalScaleUnit.lean#L71) agrees precisely with the earlier two increments at every measured shell. In scalar notation,

$$
 F_h=\frac{h^2-1}{2},\qquad A_h=\frac{(h-1)^2(2h+1)}{6}.
$$

The [signed totals](ThermalTallyInterval.lean#L52) pass the count comparison exactly when they pass the previous [unit width test](ThermalWidthTest.lean#L23) at zero amplitude count. For every $h<H$, the [difference](ThermalTallyInterval.lean#L22) $A_H-A_h$ is exactly the weight obtained by measuring the quotient shell and transporting its two increments. This uses neither continuity nor approximation by fractions.

## Which measurements can retain all earlier cuts?

A [completed refinement](ThermalRefinement.lean#L23) reaches the unit and retains all the old reachable endpoints. The test contains no count or prescribed scaling. The old spread $t=1/h$ is itself the first positive endpoint. If the new spread is $u=1/H$, retaining $t$ means $t=k u$ for a recovered positive count $k$. This forces $H=kh$. Conversely the old rank $i$ is represented at rank $ki$ in the new measurement. [This equivalence](ThermalLiftReach.lean#L22) works before either measurement is required to reach one.

Reaching one also forces $H$ to be a count. Since $kh=k+km$, a completed refinement [exists exactly when](ThermalRefinement.lean#L51) $m$ is the quotient of a nonnegative count by a positive count. There is no assertion that every scalar has this form.

For each such $k$, take the actual tallies at $k$ and $H=kh$. Reading the first tally with the two discrepancies gives $F_k$ and $A_k$. Ask which trial $G,N$ at $h$ gives the second tally. The [test](ThermalRefinedReading.lean#L24) is

$$
 F_k+C_k N=T_H+(H-1)\alpha,\qquad
 A_k+D_k G+J_k N+(H-1)\beta=U_H .
$$

The [equivalence](ThermalResolution.lean#L24) works in both directions. Any such reading forces preservation of every old cut. Every completed refinement gives exactly the measured pair. The [interval theorem](ThermalResolvedWeight.lean#L22) allows the two endpoints to be read at unrelated resolutions.

At $m=1/2$ the original spread is $2/3$. The original measurement cannot reach one. Both refinements below preserve the old cuts $0,2/3$.

| Multiplier $k$ | New diagonal $H$ | $T_H$ | $U_H$ | Recovered $F_h$ | Recovered $A_h$ |
| --- | --- | --- | --- | --- | --- |
| $2$ | $3$ | $3$ | $5$ | $5/8$ | $1/6$ |
| $4$ | $6$ | $15$ | $55$ | $5/8$ | $1/6$ |

The [closed example](ThermalResolutionModel.lean#L21) realizes both refinements of this same shell. The weight from this shell to $h=2$ is $5/6-1/6=2/3$.

## Why do consecutive cuts disappear?

Take a positive stage of the [retained evaluation](README.md#repetition-and-exact-return). Its current and next form diagonals satisfy

$$
 h=1+m,\qquad H=1+h^6.
$$

If a boundary belongs to both grids, its two ranks $i,j$ satisfy $iH=jh$. Substituting for $H$ shows that $i$ is a multiple of $h$. Since the boundary lies in the unit interval it must be $0$ or $1$. [The proof](ThermalLiftIntersection.lean#L24) includes the converse.

Likewise a common refinement must have a diagonal that is a positive count multiple of both $h$ and $H$. The [same calculation](ThermalLiftCoprime.lean#L38) forces it to be a multiple of $hH$. The product measurement itself exists. [It retains every boundary](ThermalLiftMerge.lean#L23), and every measured grid retaining both retains all of its boundaries. This minimality concerns the grids produced by the perpendicular readings. Simply taking the union of the two sets of cuts can produce unequal intervals.

The [joint count](ThermalMergedCounts.lean#L26) is $(hH)^2=h^2H^2$ ordered reports. For $h=2$ and $H=65$ this gives $130^2=16{,}900$. The common grid can read the first endpoint with multiplier $65$ and the second with multiplier $2$. Their difference gives exactly the same positive weight as the quotient measurement. The [closed example](ThermalMergeModel.lean#L22) realizes the loss of a cut and its recovery on the product.

This conclusion is local to two consecutive peaks. The first three diagonals are $2$, $65$ and $1+65^6$. The third is even, so the common grid for the last two already carries the first. Multiplying all three would overcount the least refinement. The [exact check](test_thermal.py#L1954) tests this distinction.

## How much of the temperature data selects a grid?

At one retained observation, use the [two fitted ratios and their two cells each](COUPLED-ENTROPY.md). Let $m$ be the outer squared radius and $h=1+m$. The first outer and contact quadrances are $2T=m/h$ and $2S=1/h$. The second quadrance in either pair satisfies three times the second equals twice the first. [All four cells](ThermalFourRanks.lean#L60) use the measured forms.

The difference between the two **contact** readings is

$$
 u=2S-\frac{4S}{3}=\frac{1}{3h}.
$$

This small gap determines the entire common partition. The [four ranks](ThermalFourRanks.lean#L23) in units of $u$ are

| Measurement | Quadrance | Rank |
| --- | --- | --- |
| First contact | $2S$ | $3$ |
| Second contact | $4S/3$ | $2$ |
| First outer | $2T$ | $3m$ |
| Second outer | $4T/3$ | $2m$ |

Suppose any measured grid can reach both contact readings. [Positive differences of its endpoints](ThermalSpanDifference.lean#L23) are reachable. In particular the grid reaches $u$. Hence it reaches every recovered count multiple of $u$ up to one. This includes the two outer readings and the unit itself. There was no need to demand that the trial grid reach one. Conversely any grid retaining all these cuts reaches both contact readings. [The comparison](ThermalFourGrid.lean#L23) is exact in both directions. Neither contact reading alone forces this conclusion. For example, with $h=2$ the two readings are $1/2$ and $1/3$. Each can be reached separately with a coarser partition.

The partition of width $u$ [occurs on an actual matched sphere](ThermalFourGrid.lean#L56) and has $3h$ intervals and $9h^2$ ordered reports. The four ranks sum to $5h$. Dividing by $3h$ gives the shift $5/3$ in the lower endpoint of the direct entropy interval. The [joint theorem](ThermalFourReturn.lean#L23) identifies this with the existing entropy measurement on the same observation.

| Observation | $h$ | Intervals | Contact ranks | Outer ranks | Sum of ranks | Ordered reports |
| --- | --- | --- | --- | --- | --- | --- |
| First positive | $2$ | $6$ | $3,\ 2$ | $3,\ 2$ | $10$ | $36$ |
| Second positive | $65$ | $195$ | $3,\ 2$ | $192,\ 128$ | $325$ | $38{,}025$ |

The [closed example](ThermalFourModel.lean#L21) realizes the comparison on the first positive observation. The [rational checks](test_thermal.py#L1922) also test candidate grids whose last reachable endpoint falls short of one. Choosing to compare the fitted modes is a question about the recovered geometry. The result determines a partition for these readings and gives no evolution law.

## Scope

Retaining the rows of a collection preserves their individual measurements. The grid at the new peak alone loses every interior cut of the preceding peak. The product gives the **least** number of intervals in a measured partition carrying both sets of cuts. Every positive count multiple works, so both $130$ and $260$ intervals suffice in the example. There is no requirement to replace the collection by that one partition. The proof identifies the radial interval weight and the number of ordered partition reports. [Full projection readings](UNIT-PARTITION.md) still have distinctions outside any bounded collection of count labels. A physical multiplicity, a compulsory evolution, freezing and a reset have yet to be derived.
