# How the two spheres select a unit partition

On the unit shell the partner sphere has squared radius $1/2$. Take a point on that sphere. Its two perpendicular components have squared lengths $a,b$ with $a+b=1/2$. Keep $b$ and ask what completes it on the sphere of squared radius one. The answer is $1-b$. This compares two actual readings.

| First reading $a$ | Common reading $b$ | Completion $1-b$ | Interval |
| --- | --- | --- | --- |
| $0$ | $1/2$ | $1/2$ | $[0,1/2)$ |
| $1/4$ | $1/4$ | $3/4$ | $[1/4,3/4)$ |
| $1/2$ | $0$ | $1$ | $[1/2,1)$ |

Every row of this example occurs. Only the first and last can participate in an exact partition of the unit. The middle one overlaps both. The yes/no question about the next peak can distinguish that middle reading from each of the others.

The [partition theorem](ThermalSpanReturn.lean#L23) and [report theorem](ThermalSpanReports.lean#L23) start independently at the [unchanged datum](../polarization/RHPolarSelection.lean#L46). Both apply to every admissible unit. The [first closed example](ThermalSpanModel.lean#L22) gives an actual partition and a shell with none. The [second](ThermalSpanReportsModel.lean#L22) exhibits the finite code, its limitation and the next partition on a single solution. All comparisons of values identify names of the same row.

## Which intervals does the geometry supply?

Fix a unit $e$. Measure a compact shell of squared radius $m$ and its matched partner sphere of squared radius $q$. Write $h$ for the form diagonal and $t$ for the spread. The [matched sphere](ThermalSpanNext.lean#L22) gives
$$
h=1+m,\qquad ht=1,\qquad q=tm,\qquad q+t=1.
$$

Split a point into its projection along $e$ and its perpendicular remainder. The [reading](ThermalOrthogonalRead.lean#L21) records the squared lengths of the two components. The [split theorem](ThermalOrthogonalRead.lean#L28) proves that every nonnegative pair adding to the squared radius occurs, including both extremes. No choice of perpendicular axis is part of the reading.

The [two successive readings](ThermalProjectionSpan.lean#L21) use $a,b$ on the partner sphere and $b,c$ on the unit sphere. Equality of the middle reading means
$$
 a+b=q,\qquad b+c=1.
$$
It follows that $c=a+t$. Conversely every $0\le a\le q$ admits [exactly this endpoint](ThermalProjectionSpan.lean#L25). The interval width comes from the two spheres. There is no spacing, rank, or rounding rule in this definition.

The [change of resolution](RESOLUTION.md) compares these readings across shells, recovers the measured weight from partitions, and identifies the common grid of the four thermodynamic readings.

## When do the readings reach the unit?

Start at the origin. Keep all endpoints obtained by repeating the two readings. [Reachability](ThermalSpanReach.lean#L21) uses the least closed collection, expressed by quantifying over all collections containing the starting row and closed under the comparison. No time sequence or external natural numbers occur here.

The [reachable endpoints](ThermalSpanReach.lean#L33) are precisely the values $it\le 1$ with $i$ a recovered count. Reaching $1$ is [equivalent](ThermalSpanReach.lean#L65) to $m$ itself being a count. This holds for every nonnegative squared radius. If $it=1$, cancellation gives $i=h$. The last step is nonzero, so the predecessor of $i$ gives $m$. Conversely $i=1+m$ works on any count shell.

For a compact projection of squared length $u$, the [partner reading](ThermalProjectionSpan.lean#L49) is $tu$. The [starts admitting another step](ThermalSpanGrid.lean#L22) therefore pick out exactly the compact projections that are counts. This characterization obtains the same set as the [projection census](PROJECTION-COUNTS.md) without restricting the initial readings to counts.

## Why can no other cover work?

Consider **any** collection of starting rows of actual intervals. Ask whether every test $0\le z<1$ lies in exactly one interval up to row agreement. [The test](ThermalSpanCover.lean#L23) assigns a common boundary to the interval beginning there. It imposes no finiteness, ordering, grid or width on the proposed collection.

* At zero a cover has to use the start zero. Suppose it uses the interval from $a$ to $c$. To cover $c<1$, the next starting row cannot exceed $c$. A start before $c$ that covers $c$ would overlap the previous interval, since all widths are equal. Thus [every generated start is forced](ThermalSpanForcing.lean#L21). This part needs no counts.
* For count $m$, take any test $z$. The compact coordinate $hz$ lies between zero and the count $h$, excluding $h$. It has a [unique count interval](ThermalUnitFloor.lean#L43), proved by count induction without a global assumption on the size of scalars. Scaling back gives the [cover by generated starts](ThermalSpanCover.lean#L32). Any extra start would overlap the interval already covering that very test. This [proves uniqueness](ThermalSpanForcing.lean#L53) for arbitrary proposed covers.
* If $h$ is bounded by any recovered count, [existence of a cover](ThermalSpanBound.lean#L50) is equivalent to $m$ being a count. At each count the unit has already been reached or the [next start is forced](ThermalSpanBound.lean#L21). The latter cannot persist through the given bound. The statement about arbitrary covers makes no claim of count cofinality. For example, $m=1/2$ gives $q=1/3$, $t=2/3$. Covering zero forces the first interval to end at $2/3$, where no next interval can start.

## What does this measure?

On a positive count shell the [two fitted ratios](ThermalSpanFit.lean#L23) read off the ends of the partition. The first interval ends at $2S$. The last begins at $2T$. These tests characterize both ratios uniquely. Here $S$ is fitted at the reciprocal radius and $T$ at the outer one.
$$
2S=t=\frac{1}{1+m},\qquad 2T=q=\frac{m}{1+m},\qquad 2S+2T=1 .
$$
The common value occurs precisely at $m=1$. Neither ratio reaches $1/2$ at a positive count shell. This gives a geometric width to the [fraction of reports admitting the peak](PROJECTION-COUNTS.md#reading-the-two-ratios-as-fractions-of-possible-reports).

If the unit is reached at an attained maximum, [the next maximum also has an exact partition](ThermalSpanNext.lean#L38). The next squared radius is $n=h^6$. Its first width is consequently $t^6/(1+t^6)$. The theorem applies to the evaluated collection with its old rows retained. This comparison supplies no physical rule requiring that operation.

## What happens at the reciprocal shell?

At any positive retained stage the [nearest contact](CONTACT-COOLING.md) has squared radius $p$ with $mp=1$. Its own matched sphere has squared radius $t$, and its spread is $q$. The [contact comparison](ThermalSpanContact.lean#L24) checks that the sphere really consists of matched inputs at this contact.

Now compare two ways to reproduce the unit.

**Take one interval from each sphere.** Starting with the outer measurement gives $[0,t)$ and then $[t,1)$. Starting with the contact gives $[0,q)$ and then $[q,1)$. Both work. [Each order fixes its own cut](ThermalSpanDual.lean#L37) uniquely.

**Ask each sphere to cover the unit by itself.** If the first interval has width $t$, there must be another interval starting at $t$ because $t<1$. The largest possible start on that sphere is $q$. Hence $t\le q$. Reversing the roles gives $q\le t$. The [two covers exist together](ThermalSpanDual.lean#L62) exactly at $q=t$. This proof of necessity compares arbitrary families before counting them or using any time order.

For the retained observations the outer sphere always has its own partition. The [joint theorem](ThermalDualPartition.lean#L24) identifies the following equivalent statements.

* The contact sphere also admits its own partition.
* The two mixed orders have the same cut, $q=t=1/2$.
* The two fitted ratios agree, $T=S=1/4$.
* The peak has squared radius one.
* This is the first positive observation.

| Observation | Outer and contact squared radii | Outer interval width | Contact interval width | Separate partitions | Mixed orders |
| --- | --- | --- | --- | --- | --- |
| First | $1,\ 1$ | $1/2$ | $1/2$ | Both | Both cut at $1/2$ |
| Second | $64,\ 1/64$ | $1/65$ | $64/65$ | Outer only | Cuts at $1/65$ and $64/65$ |

The [closed example](ThermalDualPartitionModel.lean#L21) realizes the change in one solution. At the second observation the first contact interval would end at $64/65$, but the latest possible start of another is $1/65$. The two mixed orders still reproduce the unit. Nothing in this comparison requires a separate contact partition at every stage. Treating its loss as a compulsory freeze or reset would add a physical rule.

## Why the count cannot describe every possible report

For any attained maximum, take two arbitrary compact projection readings $a,b$. Ask whether some matched cell with those readings can produce the next peak. The [peak test](ThermalSpanPeak.lean#L29) answers yes exactly for equal readings. The proof works on the full sphere before the partition is selected. The existence of some matching cell does not determine the output of every pair of points giving that report.

On the generated starts this test has a [code using the $h$ count labels](ThermalSpanPeak.lean#L83). On the full sphere at **any positive squared radius** the same test admits [no code bounded by a recovered count](ThermalSpanPeak.lean#L69). The [coding question](ThermalSpanPeak.lean#L60) allows multiple codes per reading and any decoder respecting equality of rows. It does not ask that codes be ordered or that points have unique names.

The [obstruction](ThermalProjectionTags.lean#L19) uses the upper endpoint and a smaller positive shell. With one more available code, reserve a code of the upper endpoint. It cannot occur on the lower half, since equality of codes must imply equality of readings. On that lower half, use the reserved code in place of the highest code if needed. This reduces the available range by one. Induction ends with a positive shell and no code for its endpoint.

The [exact arithmetic checks](test_thermal.py#L1730) try all subsets of a mesh of possible starts at seven sample radii, test the two orders at rational cuts, and test a two-code attempt on three distinguishable projections. The proofs above apply to arbitrary observations.

The count is thus exact for the division of the unit by the two perpendicular comparisons. Additional readings outside it are detectable even by a single binary question. Identifying the distinctions that constitute physical states remains open. No probability measure, required evolution or reset was used.
