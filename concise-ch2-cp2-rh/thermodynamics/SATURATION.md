# Growth, cold suppression and the closure of the observations

Start at the blank. At each step keep every input and every output of the two matched tables, as in [retention](ThermalPairedCells.lean#L26). The [main theorem](ThermalSaturationReturn.lean#L29) uses the unchanged [selection datum](../polarization/RHPolarSelection.lean#L46). It tests three different collections inside one solution.

| Collection | What another evaluation does | Blank readings |
| --- | --- | --- |
| A positive finite stage $V_n$ from the blank | Adds a genuinely new row | Exactly one quadrance has a single blank row |
| All rows $H$ reached at some recovered count | Leaves $H$ fixed | Every shell with a blank has at least two |
| All outputs $E$ of either table on the full plane | Leaves $E$ fixed under both retention and ordered reproduction | Every shell with a blank has at least two |

Here a blank at quadrance $q$ means that some input in the collection gives a blank partner reading against some point on that shell. We count the **rows of those points**, as in [the shell test](BLANK-ROWS.md). A finite stage has a finite number of evaluations. Its set of rows need not be finite.

## A single blank forces a new output

Take any blank against an input $y$ at a point of squared radius $r$. Let $i$ be the squared radius of $y$. Read $d=K(y,y)$ and write $m=d^2$. The [diagonal calculation](ThermalGrowth.lean) gives $m>i$. The [contact comparison](ThermalContactFloor.lean#L50) gives $1/m\le r$, with equality only if $i=m$. Thus $1/m<r$.

The [next observation](ThermalBlankAdvance.lean#L25) has a blank against $d$ at squared radius $1/m$. It also has at least two at the old radius. In recovered coordinates the two points are $(1/d,b)$ and $(1/d,-b)$ with $b^2=r-1/m$. This argument only needs the next collection to contain the compact diagonal outputs of the old one.

If the old shell had a single blank, the row of $d$ [must be new](ThermalRetentionPeriod.lean#L66). An old representative of that row would already give the two distinct blanks. This works for arbitrary collections, including ones for which no maximum or previous stage has been supplied.

## Which shells are suppressed?

Fix a point $x$ with squared radius $r$, compact form diagonal $h=1+r$, quadrance $q=r/h$ and kernel diagonal $D=h^3$. [Cold suppression](ThermalCold.lean#L20) means that for each positive count gain the point response is below the prescribed threshold throughout a sufficiently small range of positive count ratios. This is a statement about all such gains. At any finite ratio the actual point response is positive.

The [joint equivalence](ThermalColdReached.lean#L56) gives four ways to recognize the very same property.

1. The response at $x$ is cold-suppressed.
2. Some recovered count $n$ satisfies $nq>1$.
3. Some row of $H$ gives a blank on the shell of $x$.
4. From some count onward, every finite evaluation gives at least two distinct blank rows on that shell.

The point witnessing the blank need only share the quadrance of $x$. It need not be $x$.

### From the response

The earlier [power test](ThermalCold.lean#L46) is $D^k>2$ for some count $k$. The [repeated interval](ThermalRepeatedBand.lean#L24) for $h^i$ has endpoints $iq,ir$. The same product read as a single cell has endpoints $1-h^{-i},h^i-1$. Compatibility of these two measurements gives

$$
1-h^{-i}\le ir,\qquad iq\le h^i-1.
$$

Set $i=3k$. If $D^k>2$, then $2ir>1$. Multiplying out $hq=r$ gives $(2i+1)q>1$. Conversely $nq>1$ implies $h^n>2$ and therefore $D^n>2$. This [derives the count test](ThermalColdCount.lean#L62) independently of the iteration.

### From the contacts

At count $n>0$ the peak squared radius $m$ is a count with $m\ge n$. The [three cases](ThermalBlankCount.lean#L24) are exactly $(m+1)q<1$, $(m+1)q=1$ and $(m+1)q>1$. A witnessed blank belongs to some stage. It still belongs at the next positive stage, so doubling the count $m+1$ there suffices even in the equality case. Conversely $nq>1$ [forces a split](ThermalBlankCount.lean#L51) at count $n$ and every later count.

For instance $q=1/65$ has no blank at the first stage, a single blank at the second and at least two thereafter. The gain test $66q>1$ detects that same shell. It does not give the first stage at which the split appears.

[Every nonorigin point is suppressed if and only if the recovered counts exceed every positive scalar.](ThermalColdCofinal.lean#L25) In one direction use a count above $1/q$. In the other use a shell with $r=1/g$ for each positive scalar $g$. Since $q\le r$, any count with $nq>1$ exceeds $g$. No cofinality principle is assumed.

## What closes, and what can recur?

The [reached collection](ThermalReachedRows.lean#L22) has a finite witness for each of its members. Two witnesses at counts $a,b$ can be used together at count $a+b=b+a$. This proves that evaluating $H$ adds nothing. Induction from the blank proves that every closed collection containing the blank rows contains $H$. Thus $H$ is the least such collection.

[Every positive recurrence is stationary](ThermalRetentionPeriod.lean#L24), even for a collection without a peak. If a later collection equals the starting one, it already contains all the first outputs. Conversely one-step closure suffices to keep every further observation inside. This rules out a nonconstant cycle of the collections under retention. The theorem leaves other changes of observation open.

The [entire set of emitted labels](ThermalLabelsFixed.lean#L23) contains $H$. It is exactly the scalar cubes. Both retention and the earlier [opposite-cell rule](../RHRepeatTable.lean#L25) fix this set. Every comparison of two outputs can also be reproduced on opposite readings of one compact cell with **all** the same compact and partner values.

## Why even the complete label set is insufficient as a state

Every solution [supplies three positions](ThermalNoLabelCopy.lean#L23) with the pattern

$$
Q(e,e),\quad Q(j,e),\quad Q(j,f),\quad \neg Q(e,f).
$$

One realization is $j=e+f$ in the recovered perpendicular frame. Two scalar rows sharing a contact must agree everywhere. If a map sent all positions of a solution to scalar labels and preserved and reflected every contact, the images of $e$ and $j$ would agree at $f$ as well. That contradicts the pattern. [The obstruction](ThermalNoLabelCopy.lean#L35) applies even with arbitrary renaming and without an injectivity requirement.

Consequently neither a retained stage nor the full set of labels with the inherited comparisons can serve as a full solution on its own. Their evaluation uses the surrounding geometry. The [closed example](ThermalSaturationModel.lean#L24) exhibits the two fixed collections, a point outside the labels, a finite single blank that splits on $H$, survival at the origin and suppression at the unit, all on the same model.

The [finite-return comparison](FINITE-RETURNS.md) also tests what happens when each evaluation keeps only the new paired outputs. Every finite return is fixed even under that rule. The least nonempty fixed collection is again $H$. Uniqueness for this rule is equivalent to arbitrarily fine scalar precision in the measured contact energy.

This separates continuing growth of observations from growth of the ambient solution. The results do not assign physical time to retention, force a finite freeze, identify the resulting label collection with the physical state, or derive a reset.
