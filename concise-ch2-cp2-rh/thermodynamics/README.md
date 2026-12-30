# Thermodynamics from the return datum

Start with the [direct comparison](ThermalExact.lean#L49). Its input is exactly that of [polar_select](../polarization/RHPolarSelection.lean#L46) at the internal critical-line commit `4fe8bb34e`. One comparison is positive and the two local return equalities hold. There is no measure, evolution, distinguished unit, predecessor or temperature in this input. The construction works at every recovered unit. All scalar equalities here mean agreement of comparison rows.

[Which thermodynamic laws follow?](THERMODYNAMIC-LAWS.md) The measured temperature is the unique supporting slope of energy against raw entropy. The combined direct entropy intervals increase strictly along the retained observations. The normalized entropy has a unique zero endpoint, and every positive scalar tolerance has a measured temperature threshold. Positive finite contacts never attain zero. The [scalar precision test](ThermalColdEntropyTest.lean#L24) characterizes when the sequence reaches every positive scalar tolerance.

[How do the radii recover the temperature?](ENERGY-TANGENT.md) Two pairs of radii give a raw energy change and an entropy interval. Dividing by each value in the direct interval gives exactly the range between the two measured temperatures. The two modes occur at every positive scalar temperature with $2T<1$. An actual neighboring measurement excludes each wrong trial slope.

[Which paired reading is conserved?](SPREAD-BALANCE.md) Weight each raw energy by the first spread of its own shell. Twice the resulting sum plus the product of the second form diagonals is four. The spreads are determined by the projection counts. Comparing any two ordered positive stages fixes both the relative coefficient and the constant.

[Can a retained observation freeze?](ENERGY-ENDPOINT.md) The excess of the weighted energy above one half is exactly $54$ times the product of the two measured shell totals. At every positive finite stage it remains positive. Its temperature equation has two formal zero-gap orientations. The independently measured order leaves only the cold contact with the outer temperature at one half. For every positive count multiplier, all sufficiently late observations have a gap smaller than the original gap divided by this multiplier.

[Which returning collection resolves every energy precision?](RETURN-PRECISION.md) Compare the weighted energy of a single diagonal and its contact with one half. Each positive precision test detects exactly whether some member has squared radius above the corresponding gain. Together the answers distinguish all returning collections. The greatest one resolves every positive gain. For the least nonempty one generated from the unit, this holds exactly when the recovered counts exceed every positive scalar.

[Can counts recover both measured products?](COUNTED-PRODUCTS.md) On any grid reaching the two contact quadrances, count four ordered reports within the spreads, within the whole unit and within the differences of quadrances. Dividing the last two counts by the first gives the form product and the calibrated product. Every finer resolution scales all three counts by the same fourth power.

[What determines the shell weight?](RESOLUTION.md) Count single and paired reports at the unit shell and its product. Their common discrepancies per shell are forced to be $1/2$ and $1/6$. Composing in both orders with that reference fixes the reading of every measured shell. Whenever the endpoints can also be counted at finer resolutions, these give the same interval weight.

[Which measurements can share a grid?](RESOLUTION.md#how-much-of-the-temperature-data-selects-a-grid) At a single positive observation the two contact quadrances force a grid carrying all four thermodynamic quadrances. Their gap is $1/(3h)$ with $h=1+m$. The four ranks add up to $5h$, giving the lower entropy shift $5/3$. Comparing two consecutive peaks asks a different question. Their grids share only zero and one. The smallest measured partition carrying both has $h(1+h^6)$ intervals.

[How does geometry select the grid?](UNIT-PARTITION.md) Project a point on the matched sphere, then keep its perpendicular reading and complete it on the unit sphere. The two readings determine an interval of width equal to the spread. Starting at zero, these intervals reach one exactly for count shells. There is then a unique exact cover, even among families supplied without any spacing or size. On the full sphere, no bounded set of count labels preserves every answer to the peak test.

[Can the outer and contact shells both cover the unit?](UNIT-PARTITION.md#what-happens-at-the-reciprocal-shell) Taking one interval from each works in both orders. Each can do it separately exactly when the two cuts agree. In the retained observations that happens only at the first positive stage, with $T=S=1/4$. Nothing requires both to keep doing so separately.

[What can we count on a shell?](PROJECTION-COUNTS.md) On the unit shell there are four ordered pairs of count readings. Two can give the same peak output of $8$. At any squared radius $m$ that is a recovered count, the number of ordered reports is $C=(1+m)^2$. A report can produce the next peak exactly when its two readings agree. The contact ratio $S$, the next peak's squared radius $m'$ and the weight $W$ of the interval from $m$ to $m+1$ each recover this count.
$$
 C(2S)^2=1,\qquad m'=C^3,\qquad W+\tfrac16=C.
$$
The first two comparisons use a positive retained stage. The third holds on every count shell, including the origin.

[The returned labels](RETURN-LABELS.md) allow equivalent statements of the input without naming a blank row. Let the return use any label common to all directions. Two labels [agree in one direction and differ on another test](ThermalLocalSplit.lean#L26). Equivalently, [one test outside a direction has a positive reading](ThermalLocalSplit.lean#L42). The same distinction can be stated as [one change under a projection link](ThermalMovingLabel.lean#L48). The proof recovers the whole blank row before kernel selection. At every unit the partner diagonal then identifies it.

[Can a whole collection repeat a cycle of labels?](FINITE-RETURNS.md) Individual labels can alternate. For the operation that takes all paired readings, every collection returning after a positive finite number of evaluations is already fixed after one. This includes collections without a greatest radius. There is a unique nonempty fixed collection exactly when the contact energy of the retained observations eventually falls below every positive scalar tolerance. Cooling at every recovered count precision holds unconditionally.

[Can the two tables produce the blank themselves?](PAIRED-RETURN.md) Yes. Every nonempty input emits the unit. Starting with the unit alone, the first paired evaluation misses the blank. In the second evaluation two partner cells share one input and produce mutually inverse labels. Their adjoint comparison is $-1$, so the third evaluation produces the blank on the compact side. The paired iteration reaches exactly the least nonempty collection closed under these readings. No contact clause or copying is needed.

[Can the cells reproduce every old row?](CELL-REPLACEMENT.md) Start with the unit row and replace each collection entirely by the compact outputs, the matched partner outputs and the partner readings at the original contacts. Two perpendicular points on the first matched shell reproduce the unit. From that one case, every old row reappears at every step and a new row answers a previously unanswered test. From the first replacement onward this reproduces the whole earlier retention construction with a shift of one count.

[How much energy changes?](MEASURED-ENERGY.md) The quotient of the measured shell totals fixes the factor in the raw entropy change. The same interval supplies both endpoint energy equations. On the observations just described, the outer ratio rises by exactly the amount the contact ratio falls. The outer energy gain exceeds the inner loss because the two sides have different measured heat capacities. Both the difference in energy and the ordering of the capacities are proved.

[How close is the contact energy to zero?](MEASURED-ENERGY.md#how-much-remains-on-the-contact-side) The two shell readings give $2U+3Z=2r$ at first squared radius $r$. At peak squared radius $m$, the contact energy $C$ satisfies $1/(2m)<C<1/m$. Thus at any positive count precision $g$ it satisfies $0<gC<1$ at every retained count from $g$ onward.

[Which observation came first?](ORDER-FROM-CONTACT.md) Take the nearest contact of a second retained collection. The first collection is strictly smaller exactly when none of its rows answers that contact. The same order is visible in the crossed kernel readings, the two fitted ratios, the measured product, the direct entropy intervals and the two energy readings.

[What identifies the very next observation?](SINGLE-BLANK-SUCCESSOR.md) A shell with exactly one blank has quadrance $q=1/(1+m)$, where $m$ is the greatest squared radius of the input rows. The next quadrance is $q^6/(1+q^6)$. Keeping just the new diagonal from either table gives the same answer as keeping every row. Among retained observations, the two fitted ratios and the gaps between direct entropy intervals independently distinguish one evaluation from a jump over several.

[Closure of the observations](SATURATION.md) connects the cold-response test to an actual contact. A shell is suppressed at every recovered count precision exactly when some reached row gives a blank on it. Every single blank forces a new compact output. The union of all stages is already fixed, and even the set of all output labels lacks a contact pattern required by the datum.

[Between consecutive peaks](BLANK-PASSAGE.md), the quadrances that pass directly from no blank to several are exactly the positive mixtures of the two peak spreads. No such quadrance has a single blank at any retained stage. The two adjacent measured intervals supply one such mixture. Averaging both the form and spread gives an exact positive excess over the single-shell product.

[Counting blank rows](BLANK-ROWS.md) gives a second way to find both fitting ratios. At exactly one quadrance, a single point up to row agreement gives a blank partner reading against the retained collection. Reading a doubled candidate as quadrance selects the contact ratio. Reading it as spread selects the peak ratio. Every positive continuation splits the previous single blank into at least two distinguishable rows.

The [shell total criterion](TOTAL-CUTOFF.md) starts from the two interval comparisons. Among all covering reports that compose and respect the measured endpoints, a finite total of the emitted differences exists **exactly when $2T<1$**, where $aT=b$ for the positive recovered counts. The report and the total are both quantified. The criterion holds at every recovered unit.

The [radial weight](#a-radial-weight-that-survives-subdivision) is positive and additive under every measured interior cut. Its derivation starts before the application of the amplitude. The [weight theorem](ThermalWeights.lean#L49) also proves positivity of the weighted shell increments throughout the range selected by the unit comparison. The [interval comparison](#comparing-the-same-interval-at-both-ends) places the weighted difference strictly between the two endpoint reweightings of that same raw interval. The [converse](#why-the-two-channels-are-fixed) recovers both channel readings from composition and the upper comparison together. Their difference gives the [least upper value on diagonal outputs](#the-total-over-diagonal-outputs).

[Repeating the amplitude count](#what-does-one-repetition-determine) fixes a quadratic law for the ratios of the measured differences. Its linear coefficient yields a scalar $U$ whose order agrees exactly with the order of $T$.

[Both modes occur as measured shells](#the-two-modes-are-measured-shells). Their squared radii give the two coefficients of the normalized comparison. A single count test controls their cold endpoint. [Intervals from the same measurements](#adding-the-product-reading) compose exactly across every cut and reach every recovered count resolution on these modes.

The [two ratios together](#testing-the-number-of-factors) determine the number and individual rows of the factors among all finite products of measured form diagonals.

The [finite energy comparison](#energy-changes-at-both-endpoints) determines the common scale and additive shift on these two measured modes. It also separates their entropy intervals at distinct positive count ratios.

## Which repetitions give the same reading?

Ask the question at one point. Read the compact metric determinant $m$, the normalized amplitude $P$ from that point to the origin, the quadrance $q$ and the curvature reading $J$ on the other face at the same kernel diagonal $D$. The [local proof](ThermalLocal.lean#L32) obtains

$$
mD=1,\qquad P^2D=1,\qquad mJ=q.
$$

Hence $P^2=m$. Compare $a$ repetitions of the amplitude with $b$ repetitions of the determinant for arbitrary positive recovered counts. Independently, read the comparison after multiplication by $J^b$. The two tests have the same answer at every non-origin point. With $T$ the recovered ratio satisfying $aT=b$,

| Amplitude and metric | Curvature and quadrance | Counts | Ratio |
|---|---|---|---|
| $P^a=m^b$ | $J^bP^a=q^b$ | $a=2b$ | $T+T=1$ |
| $P^a<m^b$ | $J^bP^a<q^b$ | $2b<a$ | $T+T<1$ |
| $m^b<P^a$ | $q^b<J^bP^a$ | $a<2b$ | $1<T+T$ |

The [first test](ThermalMatch.lean#L43) uses the strict order of the powers of the reciprocal amplitude. The [second](ThermalMatch.lean#L75) uses positivity of $J^b$. At the origin $J=q=0$, so both sides of the curvature comparison vanish for every positive $b$. The origin emits the unit, a non-origin point that actually distinguishes the cases.

This selects the ratio of counts at equality. It leaves every count pair with that ratio available. It supplies no physical law requiring a state to be at equality. The [audit](check_thermal.py) checks that the direct comparison uses the metric, first response and curvature and excludes the tail tests, weighted steps, finite sums and balance equations from its proof dependencies.

The [unit comparison](#what-survives-a-change-of-step-size) tests the same threshold under composition of different shell steps. The [earlier derivation](ThermalReturn.lean#L20) and the [separate tests of the proposed sum](ThermalComparison.lean#L26) use the same starting point. They examine what follows if we study a particular way of combining the readings.

### The first output and the exceptional pair

At the first output $e$, the compact form has diagonal $1+1$. Consequently [the compact kernel diagonal](ThermalCofinal.lean#L23) is $D(e)=8$, and the metric determinant is $m(e)=1/8$. The [exceptional reversed pair](../joint-reflection/EXCEPTION.md) has readings $-8$ and $-1/8$ in ordinary complex coordinates. Indeed $z^2=-3$ gives

$$
(1\pm z)^3=1+3z^2\pm z(3+z^2)=-8.
$$

These are the negatives of those two scalar values at $e$. The $1/8$ at $e$ is a metric determinant. The $-1/8$ at the exceptional pair is a partner reading. In the [exceptional example](../joint-reflection/EXCEPTION.md), doubling the first input changes the product of the opposite pairings from three to twelve. The two readings can no longer agree in both orders.

Why does doubling work? In ordinary coordinates, rescaling the first input by $t$ changes the difference of the two compact readings to

$$
(1+tz)^3-(1-tz)^3=6tz(1-t^2),\qquad z^2=-3.
$$

For this fixed pair, the only positive scale where the readings coincide is $t=1$. At $t=2$ the compact readings are $-35-18z$ and $-35+18z$. This calculation concerns a change of input to one cell. The count shifts below change which shells are measured.

### Feeding the two readings back into one cell

The [feedback theorem](ThermalFeedbackSkew.lean#L24) tests the pairing in both orders. Here is the calculation in ordinary scalar coordinates. The [exact arithmetic test](test_thermal.py#L474) checks 81 examples, including the pole.

Write $F(x,y)=(K(x,y),L(x,y))$. If the pairing of $x,y$ is $z$, write the returned labels as $k=(1+z)^3$ and $l=1/(1-z)^3$, with $l=0$ at the pole. Use these two labels as the next two inputs. When does the partner table now give a blank?

By the [contact rule](ThermalContactCell.lean#L33), this happens exactly when $k l^*=1$. The pole $z=1$ fails that test. Elsewhere,

$$
k l^*=\left(\frac{1+z}{1-z^*}\right)^3,\qquad
k l^*=1\quad\Longleftrightarrow\quad z+z^*=0.
$$

Indeed a unit result forces equal squared norms of the numerator and denominator. Their difference is $2(z+z^*)$. Conversely $z^*=-z$ makes the terms identical. This is a test of skew adjointness using the returned labels alone.

For a skew pairing, reversal changes $z$ to $-z$. Agreement under reversal then requires $(1+z)^3=(1-z)^3$. This is also exactly the condition for the two original labels to be ordinary reciprocals. Thus

$$
kl=1\quad\Longleftrightarrow\quad 2z(3+z^2)=0.
$$

The origin gives $(1,1)$. The only nonzero possibilities are the [two exceptional values](../joint-reflection/EXCEPTION.md). Both give the same sequence,

$$
(-8,-1/8)\ \longmapsto\ (8,0)\ \longmapsto\ (1,1)\ \longmapsto\ (8,0).
$$

Every skew pairing reaches $(8,0)$ on the second evaluation. Agreement under reversal singles out the exceptional nonzero pair **before** this information is lost. Once the labels agree, feeding them back cannot distinguish the signs. Doubling the original input can.

The [second retained peak](ThermalRetentionExample.lean#L40) and [its nearest contact](ThermalRetainedContact.lean#L24) are $8$ and $1/8$. They are reciprocals, so the classification above rules out obtaining them together as the two outputs of one cell. Changing both signs preserves the squared radii $64$ and $1/64$, hence the contact quadrance $1/65$ at the endpoint of the [first passage](BLANK-PASSAGE.md#first-evaluation). The [uniqueness of the peak row](ThermalRetainedPeak.lean#L39) excludes $-8$ from that retained stage.

The period of two belongs to iteration of one ordered pair of labels. [Retaining all rows](#repetition-and-exact-return) gives strict growth from the blank. [Crossing the two contact tests](RETURN-LABELS.md#what-the-cycle-forgets) distinguishes any two successive or more widely separated positive stages even when their individual reports agree. [Comparing the readings](ORDER-FROM-CONTACT.md) determines their order as well. Which operation describes physical evolution remains open.

## Where built-in natural numbers enter

The [general theorem](ThermalReturn.lean#L20) and the [example inside any given relation](ThermalReturn.lean#L177) have the same input as the locked selection. The example constructs a positive shell and proves the opposite outcomes at $T=1/2$ and $T=1/3$ within that relation. Neither proof depends on Lean's `Nat` or on an external field model.

- `rc_count` picks the rows belonging to every predicate that contains the zero row and is closed under addition of the recovered unit.
- `rpow_at` uses the corresponding least relation starting at zero exponent and unit value, advancing by the recovered multiplication.
- [The closed existence test](ThermalModel.lean#L19) has no input. It obtains a particular relation from [polar_closed](../polarization/RHPolarSelection.lean#L111) and applies the same general example. The construction of that relation uses `FieldModel.Euclid.Complex`, then `Euclid.Line`, then `Ordered.series`, a tower indexed by Lean's `Nat`. That is a remaining dependency of this unconditional existence proof. Lean implements `Nat` as an inductive type with constructors and a recursor. The field construction has an empty axiom list.

The [checker](check_thermal.py) separately replays the fifty general results, the equivalent tests on labels, the full-relation counterexample and the recording rule from an empty kernel, checks for `Nat` in every declaration of the resulting environment, then performs the full replay including the model. It checks that every dependency path to `Nat` in every closed example passes through `polar_closed`. Lean's elaborator and the audit program themselves use natural numbers. The dependency statements here concern the mathematical proofs.

## One shell read on both faces

Let $r$ be the squared radius of a point $x$. The compact form has diagonal $h=1+r$ and the compact kernel has diagonal $D=h^3$. The origin comparison gives quadrance $q$ and spread $t$ with

$$
q+t=1,\qquad ht=1,\qquad hq=r.
$$

The determinant of the compact chart metric and of its first response is $m=t^3$. In particular $Dm=1$. [The partner construction](ThermalShell.lean) produces a point $y$ of the open ball with squared radius $q$. At $y$ the partner kernel and the forward metric determinant both have value $D$. This concerns the same diagonal value at the two corresponding radii. There is no assertion that $x=y$ or that the point $y$ is unique.

[Shell balance](ThermalShell.lean) shows that two equations determine exactly the same scalar row $J$.

$$
h^2+J=D \quad\Longleftrightarrow\quad mJ=q.
$$

In particular $J=r h^2=Dq$, $0\le J<D$, and $J=0$ exactly at the origin. These equalities include the origin without cancelling $r$.

## Why the transverse factor appears

The [independent reading on the ball](ThermalCurvature.lean#L21) uses the already recovered [change in the connection](../RHConnectionChange.lean#L69). Take the position vector $y$ itself and any perpendicular unit vector $u$ for the original pairing. Such a unit [exists at every point](ThermalCurvature.lean#L26). Let $g$ be the ball tangent form and $R$ its [curvature tensor](../RHCurvatureTensor.lean#L23). Then

$$
g_y(y,y)=h^2-h,\qquad
g_y(u,u)=h,\qquad
g_y(u,y)=0.
$$

The [curvature identity](ThermalCurvature.lean#L86) therefore gives

$$
-R_y(y,y,u,u)=g_y(y,y)g_y(u,u)=h^3-h^2=J.
$$

The vector $y$ keeps its magnitude in this calculation. The component is unnormalized. The [uniqueness proof](ThermalCurvature.lean#L107) covers all partner points on the same diagonal and every perpendicular unit. This explains the extra factor $h$ between the two algebraic shell expressions in the earlier paper. The test for the left side uses the ball table and curvature alone. The audit checks that its definition has no dependence on the compact shell formula or the metric determinant.

## What repeats and what increases

[The radius calculation](ThermalGrowth.lean) reads the output $D$ as another point in the same relation. Its squared radius is $D^2=(1+r)^6$. It exceeds $r$ by at least one, with equality in this bound exactly at the origin. Every nonempty finite union of rows has a row of largest squared radius. Evaluating the compact diagonal there produces an output outside every row of the union. This conclusion uses finiteness only to describe the collections being tested. It imposes no finiteness condition on the relation.

On every actual output $x=K(a,a)$, the next comparison satisfies $q\ge t$ and $J\ge h^2$. Equivalently $2q\ge1$ and $2J\ge D$. Equality in either holds exactly when $a$ has the origin row. The [closed model](ThermalModel.lean#L19) attains equality at $x=e$ from $K(o,o)=e$, with $J>0$. No premise says every point must be an output.

### What changes when every cell is retained?

The [retained evaluation theorem](ThermalRetainedEvaluation.lean#L25) uses the same datum at every unit. Start with any collection $S$ of compact inputs with an attained largest squared radius $r$. This includes every nonempty finite union of rows. There can be many maximizing inputs.

1. [Match each diagonal](ThermalPairedCells.lean#L40) to **all** points of the open ball having that partner diagonal. Each compact input has at least one match.
2. [Keep the old inputs](ThermalPairedCells.lean#L29) and add every compact cell output on $S$ and every partner cell output on the matched collection. Call the result $E(S)$. This is the least collection containing these three sets. The definition contains no comparison of radii.
3. [Read the largest squared radius](ThermalRetainedPeak.lean#L39) of $E(S)$. Both faces attain it at the same output row $d$, and no old input has that row.

$$
d=(1+r)^3,\qquad r_{\mathrm{next}}=d^2=(1+r)^6.
$$

Why is a single diagonal enough? For a cell with output $a$ and input diagonals $i,j$, [the two cell inequalities](../RHKernelBound.lean#L37) and [the order of the diagonals](ThermalCellPeak.lean#L32) give

$$
a a^*\le ij\le i d\le d^2.
$$

[Equality throughout](ThermalCellPeak.lean#L55) forces the two input rows to agree and their diagonal to be $d$. Conversely these conditions attain the maximum. In particular every maximizing **output** has the same row, including when different input rows separately maximize their diagonals.

For the [exceptional pair](#the-first-output-and-the-exceptional-pair) take the two compact inputs $d_0,d_0^*$ with $d_0^2=i\sqrt3$ in ordinary complex coordinates. Their common squared radius is $\sqrt3$. The mixed compact readings both have squared radius $64$. Their diagonals have squared radius $(1+\sqrt3)^6=208+120\sqrt3$. The ambiguity in one cell leaves the largest output unchanged. These particular inputs lie outside the open ball. The partner calculation above uses the matched points inside the ball.

### Repetition and exact return

[Repeat the observation](ThermalRetention.lean#L23) by the recovered count. Zero observations give the initial collection, and a successor applies $E$. [Existence and uniqueness](ThermalRetention.lean#L35) hold for all collections at every count, up to pointwise agreement. The proof uses no peak hypothesis. [Growth](ThermalRetentionGrowth.lean#L24) follows separately when a peak is attained. After $n$ repetitions all original inputs remain and the largest squared radius is at least $r+n$. At every positive count a new maximizing row has appeared. A collection with an attained maximum can neither stay fixed nor recur after a positive number of these evaluations.

The [closed example](ThermalRetainedModel.lean#L22) starts at the blank. The first two evaluations return the unit and then the cube of the doubled unit as the respective maxima. In ordinary numbers the squared radii begin

$$
0,\quad 1,\quad 64,\quad 65^6.
$$

All peak squared radii from the blank are recovered counts. Thus [reaching beyond every positive scalar](ThermalRetentionGrowth.lean#L63) by this particular iteration is equivalent to the counts being cofinal in the positive scalars. The proof that individual diagonal outputs reach arbitrarily far allowed arbitrary starting inputs.

The return equality itself admits $T=Q$ at $x=e$. The [two unit identities](../profiles/RHViewsProduct.lean#L41) give the original reading at every cell of every same-view table. Row identity preserves both faces. Every action preserving either table preserves squared radius, so [no such action](ThermalRetentionExample.lean#L24) can send an old row to the new peak. Retention enlarges the collection of observed rows in the same solution. Whether physical evolution must perform this operation remains open.

### What happens when all stages are included?

The [least closed collection](ThermalReachedRows.lean#L52) containing the blank rows contains exactly the labels reached at some recovered count. This collection stays fixed under retention. The [period theorem](ThermalRetentionPeriod.lean#L24) proves for arbitrary collections that returning to the initial collection after any positive number of evaluations is equivalent to staying fixed after one. Thus this operation cannot produce a nonconstant cycle.

The [set of all labels](ThermalLabelsFixed.lean#L23) also stays fixed under the earlier ordered opposite-cell comparison. Yet [three positions](ThermalNoLabelCopy.lean#L23) required in every solution cannot all be represented by scalar labels with their inherited contacts. This separates closure of outputs from a complete solution of the datum.

### Which ratios fit after each evaluation?

[Measure both modes](RETAINED-MODES.md) against the largest squared radius $m$ reached after $n>0$ evaluations from the blank. They fit when both squared radii are at most $m$. The [greatest fitting ratio](ThermalPeakModes.lean#L37) is unique and satisfies

$$
T_m=\frac{m}{2(1+m)},\qquad 0<1-2T_m=\frac{1}{1+m},\qquad n(1-2T_m)<1.
$$

The first two values are $1/4$ and $32/65$. For any positive count $b$, the two modes at $b/n$ fit at this stage precisely when $2b<n$, equivalently when the amplitude test below holds. This is a comparison of radii. It makes no claim that the collection already contains particular representatives of the modes.

At every positive continuation [the fitting range strictly widens](ThermalLaterPeak.lean#L26). The previous maximum still fits. Comparing the two maxima gives strictly greater energy and strictly separated entropy readings. At fixed admissible counts [both weighted cumulative readings](ThermalWeightGrowth.lean#L25) grow strictly with squared radius. The [general proof](ThermalRetainedModes.lean#L27) separates these conclusions from the question of which ratio describes a physical state.

### Which measurement cools as the collection grows?

Ask which point nearest the origin touches any retained row under the original relation $Q$. The [nearest contact](CONTACT-COOLING.md) is unique up to row agreement. At a positive evaluation count let $d$ denote the outermost row. Its nearest contact $\mu$ is the metric determinant at the preceding peak. Write $m=d^2$ and $p=\mu^2$. Then

$$
d\mu=1,\qquad mp=1,\qquad T_m=\frac{m}{2(1+m)},\qquad S_m=\frac{1}{2(1+m)}.
$$

These are the greatest measured ratios fitting the outer and contact squared radii respectively. They begin together at $1/4$. At the second evaluation they are $32/65$ and $1/130$. Every further positive continuation raises one and lowers the other by the same amount. The corresponding energy and entropy comparisons have opposite orders on the two measurements.

The [contact modes](ThermalContactFit.lean#L24) satisfy $m(2A+H)=5$ exactly. Both readings become small at every recovered count resolution. At the same denominator $a=2(1+m)$, [every diagonal output](ThermalContactResponse.lean#L26) has $D^mJP^a=Q_0$ with $0<mJP^a<Q_0<1$, where $Q_0$ is its quadrance. Suppression and a positive response hold together. The [full partner cell](ThermalContactCell.lean#L33) at $(d,\mu)$ returns the blank at every positive count. No matched open-ball pair can give that blank.

### What changes when we read the four shells together?

The [joint measurement](COUPLED-ENTROPY.md) combines the two modes at the outer peak with the two at its nearest contact. Their first quadrances sum to one and their second quadrances to $2/3$. Write $A$ for the sum of all four squared radii and $N$ for the product of their form diagonals. The four cells give the entropy interval $[A+5/3,2A]$.

Both $A$ and $N$ increase on every positive continuation. The compact diagonal of the earlier peak is a retained point strictly between the two direct intervals. At the first stage the interval is $[14/3,6]$ and the intervening point is $8$. The raw and normalized energy sums differ by one and increase by the same positive amount. [The proof](ThermalCoupledReturn.lean#L28) also fixes all these readings up to row equality for the same reciprocal first radii.

### Can either product count the states?

[Compare the two shell totals](SHELL-TOTALS.md) at the very same emitted point. The product of their least upper values $Z=Z_T Z_S$ is itself the least upper value of products measured on a common output. With $F$ and $G$ the products of the first and second form diagonals respectively, $G+108Z=3$ and $N=(9F)^2Z$. Every positive continuation decreases $Z$ and increases $N$. The radial interval for $Z/Z'$ lies below the increase in $A$, giving a positive entropy change even with the raw totals.

The first two stages have $Z=1/144$ and $Z'=64/116379$. Always $0<Z<1$. If $N$ is a recovered count then $m$ divides nine. Every positive continuation from a positive stage has a peak squared radius greater than nine. Thus neither product is a literal finite count from the second positive stage onward.

The [projection count](PROJECTION-COUNTS.md) counts the possible reports of two inputs to a matched cell. Both inputs have actual representatives. The proof allows multiple names for one row, and different reports can give the same output. This explains what is being counted and why the count alone does not identify the number of physical states.

## The exact threshold

Let $P$ be the normalized amplitude of the compact entry from $x$ to the origin. The [amplitude proof](ThermalAmplitude.lean#L32) gives $P>0$ and $P^2D=1$ for every representative. Fix any positive counts $a,b$ in the arithmetic of the recovered axis.

The [decay test](ThermalAmplitude.lean#L23) asks whether for each positive scalar gain $M$ there is a positive cutoff $N$ such that all matched readings with $D>N$ satisfy

$$
(MJ)^b P^a < 1.
$$

This is a definition of the observable being tested. Neither the threshold nor a value for the temperature occurs in the test. The [sample theorem](ThermalThreshold.lean#L67) constructs all factors with positive product above **every** cutoff, even on points already produced by the compact diagonal. The quantifier ranges over all such points. No single evolution is assumed to visit them.

1. [Squaring](ThermalAmplitude.lean#L77) gives $(MJ)^{b+b}<D^a$ without extracting a root of order $b$.
2. If $b+b<a$, then $J<D$. Taking $D$ larger than $1+M^{b+b}$ suffices for the comparison. The argument uses powers of the recovered counts and works without an Archimedean assumption.
3. If $a\le b+b$, take $M=1+1$. For every candidate cutoff, a returned point beyond it has $2J\ge D>1$, so the strict comparison fails.

The [threshold theorem](ThermalThreshold.lean#L86) also constructs the unique scalar row $T$ with $aT=b$. Thus

$$
\text{amplitude decay}\quad\Longleftrightarrow\quad b+b<a
\quad\Longleftrightarrow\quad T+T<1.
$$

The [example inside the datum](ThermalReturn.lean#L177) proves failure for $(a,b)=(2,1)$ and success for $(3,1)$ in the same model. Both sides of the cutoff occur.

## Composition and the shell weight

For a [measured shell](ThermalScale.lean#L22) write $C=Dt$ using the spread of the point. The recovered relations give $C=h^2$ and $C+J=D$. Consider the entries of the triangular matrix

$$
M=\begin{pmatrix}D&J\\0&C\end{pmatrix}.
$$

[Multiplying the two form diagonals](ThermalScale.lean#L58) gives an actual point. Its squared radius is $r_1+h_1 r_2$. At this point the spread, diagonal, $C$ and origin amplitude are all the products of their respective readings. [Both orders](ThermalJoin.lean#L27) give the same curvature

$$
J_{12}=D_1J_2+C_2J_1=D_2J_1+C_1J_2.
$$

The two orders also [determine the weight](ThermalJoin.lean#L63). Keep the second shell fixed with $J_2>0$ and replace $J_1$ by a trial value $l$. Equality of the two orders reduces to $J_2l=J_2J_1$, so $l=J_1$. The [first output](ThermalJoin.lean#L90) of the origin provides such a reference. No trial function or additional normalization is assumed. The comparison determines the weight relative to a measured reference. Simultaneously multiplying every proposed off-diagonal value by the same factor would preserve the order comparison alone.

[The same composition](ThermalIteration.lean#L61) gives

$$
q_{12}-q_1=t_1 q_2,\qquad P_{12}=P_1P_2 .
$$

Thus every use of the same step has the same relative quadrance increment $q_2$. The proof establishes this width directly on the measured points. Using it to weight a sum is a further mathematical construction.

## The discrete balance

Fix positive counts $a,b$ and any non-origin point. [Iterate its shell](ThermalIteration.lean#L96) $b$ times. Call the resulting point $y$ and its quadrance $q$. Use the original amplitude $P$ to form the [weighted entries](ThermalFactors.lean#L22)

$$
\begin{pmatrix}R&V\\0&S\end{pmatrix}=P^a M^b.
$$

[The factors](ThermalFactors.lean#L104) satisfy $S+V=R$, $V=Rq$, and $V^b=J_y^b P_y^a$. The last identity relates the construction to the original decay test and needs no arbitrary roots. $S,V,q$ are strictly positive.

[StepBalance](ThermalBalance.lean#L21) asks for the stationary second column after one weighted step and one input of width $q$,

$$
B=SB+q,\qquad Z=RZ+VB.
$$

[The balance theorem](ThermalBalance.lean#L113) proves that for **every** such starting point a positive pair exists precisely when the tail test passes, equivalently $T=b/a<1/2$. In that range it is unique even among candidates of unspecified sign. The resulting formula is

$$
(1-R)(1-S)Z=Vq=Rq^2 .
$$

The step size can vary. This identifies the unique solution of the stated discrete balance equation at each step size.

## Finite sums and the exact remainder

For each recovered count $N$, [form the finite sum](ThermalSum.lean#L64) starting from zero and adding one term at a time. Its definition uses the recovered powers, addition and multiplication. It makes no reference to $B$ or $Z$.

$$
A_N=q\sum_{i=0}^{N-1}(R^i-S^i).
$$

Each difference $W_i=R^i-S^i$ has a [geometric realization](ThermalSum.lean#L35). There is a point with diagonal $D(y)^i$, curvature reading $J_i$ and amplitude $u_i$ satisfying $W_i^b=J_i^b u_i^a$. The term vanishes at index zero and is positive at every positive index.

For a positive balance, [define the remainder](ThermalRemainder.lean#L23) by

$$
H_N=R^N Z+(R^N-S^N)B.
$$

The [one-step identity](ThermalRemainder.lean#L41) gives $H_N=qW_N+H_{N+1}$. Since $H_0=Z$, [telescoping](ThermalRemainder.lean#L79) gives

$$
A_N+H_N=Z.
$$

The [finite sum theorem](ThermalSeries.lean#L58) supplies each sum, proves $H_N>0$ and fixes its sum row uniquely under the positive balance. Thus $0\le A_N<Z$ even at $N=0$. The [witness](ThermalReturn.lean#L177) includes $N=2$ at $T=1/3$. The next comparison tests whether this proposed balance survives a change of step.

## An exact failure under composition

There is a more basic test for this proposal than convergence. Does a single pair $(B,Z)$ work when two steps are read as one? The [product construction](ThermalComposite.lean#L24) shows that the doubled step is realized in the same geometry with the same counts. Its entries are $R^2$, $S^2$ and $W=R^2-S^2$.

Use $B=SB+q$ and $Z=RZ+VB$ twice, with $V=R-S$. The [result](ThermalComposite.lean#L51) is

$$
Z=R^2Z+(R^2-S^2)B+Vq.
$$

A single use of the proposed balance at the product step would give $Z=R^2Z+(R^2-S^2)B$. The discrepancy $Vq$ is nonzero at every non-origin step. **No common pair can pass both tests**, even if the width of the product step is allowed to vary. This also applies to the inhabited case at $T=1/3$. The obstruction concerns the pair and the stated injection of width. It leaves open which accumulation law exact return selects.

## What survives a change of step size?

[The unit comparison](ThermalAccumulation.lean#L55) asks whether the loss of a single pair of trial totals agrees with the transported quadrance width at every starting shell. It gives a unique positive pair exactly for $2b<a$. This is a different question from balancing a fresh injection at every finite step. The proof uses neither that balance nor its convergence estimates.

### Read the width at the identity

The [common coordinate](ThermalCoordinate.lean#L23) is $u=hP>0$. It satisfies $u^2=t$ and $u^3=P$, with $t$ the original spread. For the measured step write $n=2b$, $j=2n$, $m=3n$ and $i=3a$. Then

$$
q+u^n=1,\qquad Ru^m=Su^j=u^i,\qquad S+V=R.
$$

Repeat the same width addition rule $G_0(u)=0$, $G_{p+1}(u)=G_p(u)+u^p$. [Lean proves](ThermalWidthUnits.lean#L42) that $(1-u)G_p(u)=1-u^p$ and $G_p(1)=p$. At $u=1$ the first equation alone would read $0=0$. The finite recurrence fixes the value there without division, a limiting process or an extra rule for the identity.

The [three exact factorizations](ThermalProfile.lean#L64) on each measured step are

$$
\begin{aligned}
q&=(1-u)G_n(u),\\
(1-R)u^m&=(1-u)(G_i(u)-G_m(u)),\\
(1-S)u^j&=(1-u)(G_i(u)-G_j(u)).
\end{aligned}
$$

The [coefficients at the unit](ThermalRates.lean#L31) are respectively $n$, $k=3a-6b$ and $l=3a-4b=k+n$. The proof allows signed differences, including $k=0$.

### Why two evaluations suffice

Write $Y=Z+B$. The upper component of the transported pair $(Z,B)$ is $RZ+VB=RY-SB$. When a further step is appended, the two terms in its loss therefore have unit coefficients $RkY$ and $SlB$. The transported quadrance width has unit coefficient $Vn$. [WidthMatch](ThermalWidthTest.lean#L23) asks whether

$$
RkY=SlB+Vn.
$$

At the origin, $(R,S,V)=(1,1,0)$ forces $kY=lB$. At the first output, $V$ is nonzero and $R=S+V$. Substituting the common value and cancelling $V$ forces $kY=lB=n$. [Conversely](ThermalWidthTest.lean#L60), these two products give the same comparison at every shell.

[The sign and uniqueness theorem](ThermalTotals.lean#L24) gives positive totals exactly for $2T<1$, where $aT=b$. At $2T=1$, even a signed $Y$ cannot satisfy $0Y=n>0$. In the positive range the solution is unique among all trial pairs, with

$$
Y=\frac{n}{k},\qquad B=\frac{n}{l},\qquad
klZ=n^2,\qquad Z=\frac{4b^2}{(3a-6b)(3a-4b)}.
$$

[At $(a,b)=(3,1)$](ThermalAccumulation.lean#L25) the same solution gives $3Y=2$, $5B=2$ and $15Z=4$. The [closed example](ThermalUnitModel.lean#L23) instantiates the theorem on a constructed relation. In the notation $\beta=a/b$, the last expression for $Z$ gives the two denominator factors in the earlier paper. Its angular normalization and its integral over a measure are separate questions.

### Read the product as one shell

For any trial pair define the lower loss $F=B-SB$ and the upper loss $A=Y-RY-F$. [Two measured steps](ThermalMixedStep.lean#L23) give an actual product shell with diagonal $D_1D_2$. Its [unique losses](ThermalLossProduct.lean#L57) satisfy

$$
F_{12}=F_1+S_1F_2,\qquad
A_{12}=A_1+R_1A_2+V_1F_2.
$$

The term $V_1F_2$ explains the discrepancy above when the lower injection is $q$ and the upper injection is set to zero at every step. The product law works for every trial pair. For example, doubling both totals preserves composition and agreement at the origin but fails the width comparison at the first output. This separates the role of the common measured unit from composition.

## A radial weight that survives subdivision

The [weight theorem](ThermalWeights.lean#L49) uses the same input as selection. It proves that every strict interval of measured form diagonals has a unique positive weight in units of the recovered quadrance width. The weights agree under subdivision. The word *weight* here refers to the response of the paired shell measurements. No ensemble of microscopic states is part of the input.

### Before applying the amplitude

Read one shell without an amplitude factor. The [zero exponent and one shell](ThermalUnweighted.lean#L23) give $(R,S,V)=(D,C,J)$ directly. These counts require no temperature. The unit coefficients are $n=2$, $k=-6$, $l=-4$. The same two evaluations now [select](ThermalUnweighted.lean#L63) signed coefficients $3Y=-1$ and $2B=-1$. They serve to calculate finite increments.

Put $r=\langle x,x\rangle$, $h=1+r$, $D=h^3$, $C=h^2$ and $J=D-C$. The two [increment equations](ThermalRawPolynomial.lean#L23) give

$$
1+2F=C,\qquad F+3A=J.
$$

Consequently the [factored expressions](ThermalRawPolynomial.lean#L44) are

$$
2F=r(2+r),\qquad 6A=r^2(3+2r).
$$

The [sign proof](ThermalRawShell.lean#L32) includes the origin. Both readings vanish there, and both are positive for every other point. Equal form diagonals [give equal readings](ThermalInterval.lean#L23) even when the point names differ.

### How the interval is measured

For inner and outer form diagonals $h<H$, the [quotient construction](ThermalInterval.lean#L45) realizes an actual nonzero shell with form diagonal $v$ such that $hv=H$. Measure its two increments $A(v)$ and $F(v)$. The [definition of the interval reading](ThermalSubdivision.lean#L24) uses the transport of the original shell,

$$
W(h,H)=D(h)A(v)+J(h)F(v).
$$

[The endpoint proof](ThermalSubdivision.lean#L48) shows that $A(h)+W(h,H)=A(H)$ for every representative. The reading exists, is strictly positive and is unique as a row. The [cut theorem](ThermalSubdivision.lean#L71) then gives, for every measured $h<v<H$,

$$
W(h,v)+W(v,H)=W(h,H).
$$

This proves finite additivity on radial intervals. [The first cut](ThermalSubdivision.lean#L95) uses the origin, first output and the product of that shell with itself. The corresponding numerical check gives $W(1,2)=5/6$, $W(2,4)=38/3$ and $W(1,4)=27/2$. The mixed term $J(h)F(v)$ is required in the transported reading. Omitting it loses $6$ in the interval from $2$ to $4$.

### The density per unit of quadrance

At a measured shell $h$, which reading lies below every outgoing interval slope and above every incoming one? The [radial density proof](RADIAL-DENSITY.md) answers this exactly. Among nonnegative scalar rows, only $R=hJ=q h^4$ works. The [separating shell](ThermalDensityBetween.lean#L25) for a different trial $a$ satisfies $H^4=D(h)+a$. It produces an actual finite interval on which the trial fails.

The [matched metric readings](ThermalDensityGeometry.lean#L24) give the same value, and [composition in both orders](ThermalDensityOrders.lean#L24) singles it out using the measured spread and the reference shell at the unit. This fixes the radial coefficient for the interval weight above. Angular integration and a physical interpretation of this weight remain separate questions.

### The weighted readings

The [order comparison](ThermalWidthExchange.lean#L25) tests trial increments $(A,F)$ independently of the totals. Applying the measured step to the unit width coefficient $(0,n)$ gives $(Vn,Sn)$. In the opposite order the coefficient is $(nF-kA,n-lF)$. The test asks whether the two results agree, expressed with addition and multiplication alone,

$$
kA+nV=nF,\qquad lF+nS=n.
$$

The [exchange proof](ThermalWidthExchange.lean#L72) constructs a solution from the calibrated losses and proves uniqueness among every pair passing the order test. At the repeated shell $y$, the [same transfer](ThermalWeightPair.lean#L23) is $V=P^aJ(y)=P^a(F_0(y)+3A_0(y))$, where the subscript denotes the unweighted increments. This ties the two readings to exactly the same shell.

For positive counts with $2b<a$, the [weighted proof](ThermalWeightSign.lean#L63) gives positive increments off the origin and zero increments at the origin. The key [identity](ThermalDifference.lean#L37) is

$$
(u^j-u^{j+1})-(u^{j+1}-u^{j+2})=u^j(1-u)^2.
$$

For positive $u$ different from the unit, the right side is strictly positive. Thus the [average of the first $k$ differences](ThermalMeanOrder.lean#L31) exceeds the average over $l=k+n$ differences. Their difference, multiplied by $n$, is the upper increment $A$. The proof uses only the recovered counts. The [closed example](ThermalWeightModel.lean#L23) realizes the positive split and both weighted and unweighted readings in the same tables.

### Comparing the same interval at both ends

At any measured start, compose with a nonidentity step. Denote the raw additive weight by $W_0$ and the difference of the weighted upper readings by $W$. Let $p$ and $pq$ be the $a$-th powers of the measured amplitudes at the original inner and outer points. The raw readings use their $b$-fold repetitions. The [interval theorem](ThermalIntervalReweighting.lean#L25) gives

$$
pq W_0 < W < p W_0 .
$$

Both differences use the same endpoints. Each repeated diagonal $H$ satisfies $HS=R$. Multiplication of both channel readings fixes the [outer diagonal](ThermalIntervalJoin.lean#L24) by cancellation. The [two comparisons](INTERVAL-REWEIGHTING.md) use different consequences of one recurrence. At the inner end compare blocks of differences at reciprocal arguments. At the outer end compare two secants ending at the same count. The [closed example](ThermalIntervalModel.lean#L23) starts at the unit and composes with that same step at counts $(3,1)$.

[Forgetting one measured cut](FORGETTING-A-CUT.md) tests how these inequalities constrain the entropy change when two adjacent densities are reported together. The [proof](ThermalPoolReturn.lean#L25) constructs both increments on three shared endpoints. It shows that a common density cannot satisfy the original two boundary comparisons, derives the exact normalized change in the endpoints on both sides, and constructs a strictly separating pair of entropy intervals. It leaves the physical act of discarding the cut open.

### Why the two channels are fixed

The [converse](ThermalIntervalSelection.lean#L26) tests any relation that gives at least one pair $(I,F)$ on every measured multiplier pair $(R,S)$. Let $I=A+F$. The relation need not supply a formula or a unique representative. Ask whether both channels compose on every measured product and whether the upper difference $A$ lies in the closed interval $[qA_0,A_0]$ on every nonidentity step from the origin. Here $q$ is the amplitude multiplier of the step and $A_0$ is its raw upper difference.

Together these requirements are equivalent to giving the measured rows $I=(1-R)Y$ and $F=(1-S)B$. The [two composition orders](ThermalCompositionTotals.lean#L24) first reduce all reports to two unknowns. Then evaluating the upper reading on a step and its square [isolates both coefficients](ThermalSquareLosses.lean#L24). See the [ratio test](INTERVAL-REWEIGHTING.md#why-one-upper-comparison-fixes-both-constants) for the argument at arbitrary counts.

The [zero report](ThermalReportsIff.lean#L45) composes and fails the interval test. Allowing [arbitrary lower reports](ThermalFreeLower.lean#L24) with the measured upper difference passes the interval test and fails composition. The [closed model](ThermalSelectionModel.lean#L22) supplies both examples and the common solution at $(3,1)$.

**Scope.** The measurements, both tests on the actual solution and the uniqueness argument all follow from the locked input. The comparison class concerns reports on the measured pair $(R,S)$. A count of physical microstates, countable additivity and evolution remain separate questions.

## The total over diagonal outputs

The [output theorem](ThermalOutputTotal.lean#L24) answers a question about the whole set of outputs. Fix counts $a>2b>0$. Let $Y,B$ be the selected totals and $Z=Y-B$. Consider the finite upper losses $A$ on steps whose input $x$ is itself an output, meaning $K(z,z,x)$ for some $z$. The theorem proves

$$
 A<Z,\qquad
 \forall \varepsilon>0\ \exists A\quad 0<Z-A<\varepsilon ,
$$

and, for any proposed upper value $c$,

$$
 (\forall A\text{ on outputs},\ A\le c)\quad\Longleftrightarrow\quad Z\le c.
$$

This holds for the supplied report and for every covering report passing composition and the upper comparison. The [definition of an emitted loss](ThermalLeastUpper.lean#L23) uses only the actual output, weighted step, reported channels and subtraction. It mentions neither the proposed total nor the tolerance.

The [exact remainder](ThermalReportGap.lean#L23) is

$$
 Z-A=RY-SB=RZ+(R-S)B .
$$

Since $0<S\le R$ and $B,Z>0$, the gap is positive and smaller than $RY$. For any positive scalar $\varepsilon$, let $j=Y/\varepsilon$. The [diagonal construction](ThermalTail.lean#L63) gives an actual output $x$ whose compact kernel diagonal $D$ exceeds both $j^2$ and the unit. Write $g=a-2b$. The power identity $R^2D^g=1$ and $D^g\ge D$ imply $Rj<1$. Thus [the same measured step](ThermalFarTransfer.lean#L37) has $RY<\varepsilon$. The [order proof](ThermalLeastUpper.lean#L30) rules out any smaller upper value. The [closed model](ThermalOutputModel.lean#L22) realizes this conclusion at counts $(3,1)$, where the [measured equations](ThermalAccumulation.lean#L25) give $Z=2/3-2/5=4/15$.

This identifies a least upper value for the response selected by the two interval tests. It uses arbitrary diagonal outputs. No orbit is chosen, and no hypothesis says that counts exceed every positive scalar. The next section treats a different question about iteration at one fixed step.

### What happens at the cutoff?

The [converse](ThermalCutReturn.lean#L26) keeps the same class of reports as the output theorem. At and above $2T=1$, [a single reference step and its square](ThermalCutReference.lean#L28) give a positive gap $\delta$ for each report. For every emitted $x$, [the actual next diagonal](ThermalCutJump.lean#L25) satisfies $A(K(x,x))>A(x)+\delta$. Thus [subtracting the gap](ThermalCutDescent.lean#L38) improves every upper bound. This excludes a least upper value even at equality.

For $2T>1$ the [separate unboundedness proof](ThermalCutUnbounded.lean#L27) uses coverage and the interval comparison alone. It gives an emitted difference above every positive scalar. At $(a,b)=(2,3)$, the [explicit report](ThermalCutExample.lean#L26) satisfies composition as well. See [When does the shell total exist?](TOTAL-CUTOFF.md) for the three cases and their scope.

## What the fixed-step sums do establish

The [relative error test](ThermalAccuracy.lean#L24) asks whether $m(Z-A_n)<Z$ for every count $n$ beyond some count. The gain $m$ here is a test parameter. The test for an upper value separately requires every finite sum to be below it. There are two different quantifiers for the gain.

- **Positive count gains.** For a positive balance, [success for every count gain](ThermalConvergence.lean#L24) is equivalent to the cold test on the starting point described below. In particular every emitted point passes. At each emitted point the [finite sums alone](ThermalSumCut.lean#L85) admit a positive upper value passing all these tests exactly when $2b<a$.
- **All positive scalar gains.** At a positive balance, this holds exactly when powers of the starting diagonal exceed every positive scalar. At the first output $D=8$, this is equivalent to [the counts themselves exceeding every positive scalar](ThermalCofinal.lean#L23). The general proof supplies no such assumption. Any two positive upper values meeting all scalar tests [agree as rows](ThermalCofinal.lean#L71).

Two finite comparisons explain the result. For the positive balance, $R^nZ\le H_n$ and [doubling](ThermalDouble.lean#L47) gives $H_{2n}<2R^nZ$. The inverse relation $R^2D^{a-2b}=1$ converts both estimates to tests of the measured diagonal. Conversely, for an arbitrary proposed upper value, [concatenation](ThermalShift.lean) gives $A_{2n}\ge A_n+R^n A_n$. When $R\ge1$, no partial sum can exceed half that upper value. This excludes a candidate even at the boundary without supposing it solves a balance equation.

These tests concern one fixed step. Their success cannot remove the discrepancy under composition.

## What freezing would require

The [paired energy and temperature test](ENERGY-ENDPOINT.md) concerns the retained sequence. The next question concerns the response at an individual point as the temperature varies.

Hold the point $x$ fixed and vary the ratio $T=b/a$ of positive counts. For the point response, [ColdVanishes](ThermalCold.lean#L20) tests whether for every positive count gain $M$ there is a count $n$ such that

$$
n b<a\quad\Longrightarrow\quad M^b P^a<1.
$$

This tests suppression to every tolerance $1/M$. It uses counts for the tolerances. At a fixed point the datum has supplied no general theorem that the counts exceed every positive scalar. The earlier tail test varies the point and allows arbitrary scalar gains.

[The exact criterion](ThermalCold.lean#L46) is

$$
\mathrm{ColdVanishes}(x)\quad\Longleftrightarrow\quad
\exists k\text{ a recovered count},\quad D(x)^k>2.
$$

For necessity take $M=2$, $b=1$ and $a=n+1$. Squaring gives $4<D^a$. For sufficiency, $D^k>2$ implies $M<(D^k)^M$. [Power induction](ThermalCooling.lean#L33) and the [squared comparison](ThermalCooling.lean#L76) give the threshold $n=2kM$. This avoids assuming that every diagonal above one has a power above two.

At the origin $D=1$. At every actual output $x=K(y,y)$, the [next diagonal](ThermalCooling.lean#L57) has $D(x)>2$, so $k=1$ works for all outputs. Thus the origin survives and every actual output is suppressed in the cold limit. [No nonempty set of survivors](ThermalCold.lean#L92) can contain even one output per member. The statement quantifies over such sets and rules them out. It places no closure condition on the input.

[The shell result](ThermalUniform.lean#L98) constructs a threshold and all response factors at every output. For each positive count $M$,

$$
2(M+1)b<a \quad\Longrightarrow\quad 0<(MJ)^bP^a<1.
$$

Here $MJ<D^{M+1}$ because $M<D^M$ and $J<D$. The same bound works across every output. For any fixed $b$, choosing $a=2(M+1)b+1$ witnesses a ratio in the range. The origin itself has $J=0$, so survival there refers to the **point** response.

At every finite ratio the [point response is positive](ThermalCold.lean#L29). The order of the quantifiers matters. At the first output $e$, [the gain](ThermalUniform.lean#L55) $M=D(e)^a=8^a$ gives $M^bP^a\ge1$ for every positive count $b$. No single finite ratio suppresses the point response there for all count gains. A physical freeze at a finite stage would require a further argument.

[The contact criterion](SATURATION.md#which-shells-are-suppressed) eliminates the power from the test. At a point of compact quadrance $q$, suppression holds exactly when $nq>1$ for some recovered count $n$. It is also equivalent to observing a blank on the shell at some stage, and to a split at all sufficiently late stages. The [cofinality theorem](ThermalColdCofinal.lean#L25) proves that suppression at every nonorigin point is equivalent to counts exceeding every positive scalar. The proof does not assume this last condition.

## What does one repetition determine?

Keep $b>0$ fixed and start with $a>2b$. The [repetition theorem](ThermalRepetition.lean#L25) constructs the readings at $a$, $2a$, $3a$ and every shifted count $a+c$. The [test for the initial reading](ThermalModes.lean#L24) compares the unit widths against every measured shell and records $Z_a=Y-B$. It contains no rule for how $Z$ varies with $a$.

[The two rates](ThermalModes.lean#L81) give $kY=lB=n$ with $n=2b$, $k=3a-6b$, $l=k+n$. Thus $Z_a=YB$. Increasing $a$ by $c$ adds the same $3c$ to both rates. Write $v=c/a$, $x=1+3Y$ and $w=1+2B$. The products $kx=lw=3a$ determine the two multipliers. [Comparing each rate with its new value](ThermalShiftReading.lean#L45) gives

$$
(1+vx)Y_{a+c}=Y,\qquad (1+vw)B_{a+c}=B.
$$

Multiplying and collecting the coefficients gives the law at every recovered count $c$, including zero,

$$
\frac{Z_a}{Z_{a+c}}=(1+vx)(1+vw)=1+vE+v^2N,\qquad E=x+w,\qquad N=xw.
$$

This derivation precedes the fit. [ShiftFit](ThermalShiftFit.lean#L24) names the last polynomial evaluated at one shift. The audit checks that the proof at arbitrary $c$ is independent of both uniqueness arguments below.

* **Keep only two ratios.** Write $R_1=Z_a/Z_{2a}$ and $R_2=Z_a/Z_{3a}$. The two equations $R_1=1+E+N$ and $R_2=1+2E+4N$ [determine both coefficients](ThermalShiftFit.lean#L40) among normalized quadratic fits.
* **Keep the original reading and one ratio.** The [product identity](ThermalChannelEnergy.lean#L23) gives $1+N=E+6Z_a$. Together with $R_1$ this yields $2E+6Z_a=R_1$. [One repeat suffices](ThermalCalibration.lean#L40) among fits satisfying that identity. The second repeat therefore checks a prediction.

### Comparing ratios without a derivative

The two [mode comparisons](ThermalChannelEnergy.lean#L43) give $2Tx=3Y$ and $2Tw=3B$. Adding them and [multiplying them](ThermalCalibration.lean#L64) links the measured coefficients to $T=b/a$,

$$
U=TE=\tfrac32(Y+B),\qquad 4T^2N=9Z_a.
$$

Take a second count pair in the positive range. Primes denote its outputs. The [finite change theorem](ThermalSecant.lean#L33) gives

$$
U'-U=(T'-T)(xx'+ww'),\qquad xx'+ww'>0.
$$

For one mode, the common normalization gives $(Tx)Y'=(T'x')Y$. Consequently the mixed terms in $(Tx)x'$ and $(T'x')x$ [cancel exactly](ThermalChannelSecant.lean#L43). The second mode gives the other product. Equal ratios give equal $U$ and strict order agrees in both directions. This compares outputs of the same solution without requiring an evolution between them.

[Every solution](ThermalResponseExample.lean#L23) exhibits the strict comparison from $(4,1)$ to $(3,1)$. The [closed example](ThermalRepetitionModel.lean#L23) instantiates it. The [exact rational checks](test_thermal.py) give $U=7/8$ and $U=8/5$ respectively. They also test 4,760 count shifts and 1,600 ordered pairs of readings.

Writing $\beta=a/b$ gives $U=1/(\beta-2)+1/(\beta-4/3)$, the expression for internal energy in the earlier thermodynamics paper. The identification of this scalar with a physical energy still needs justification. The same paper motivates asking whether $E-2+\log N$ is selected as a normalized entropy. The finite energy comparison below determines the translation and common scale within a specific class of trials.

## The two modes are measured shells

The [geometry theorem](ThermalGeometry.lean#L25) starts with the same three inputs. Each positive count pair with $a>2b$ supplies two actual points. The multipliers $x,w$ from the repetition law are their compact form diagonals. Write $p=x-1=3Y$ and $q=w-1=2B$. These are the points' squared radii. Here $q$ denotes the second radius squared. Use $Q_1,Q_2$ for the respective quadrances to the origin.

The [construction](ThermalModeShell.lean#L24) reads each quadrance, spread, radius and diagonal on one point. It gives $xQ_1=p$ and $wQ_2=q$. Comparing with $2Tx=3Y$ and $2Tw=3B$ [forces](ThermalModeShell.lean#L46)

$$
Q_1=2T,\qquad 3Q_2=2Q_1.
$$

The product $N=xw$ is itself a [realized form diagonal](ThermalModeGeometry.lean#L52). Two quantities from the proposed normalized entropy now have geometric descriptions. Put

$$
A=p+q=E-2,\qquad G=pq,\qquad H=N-1=A+G.
$$

Here $A$ refers to this sum of radii squared. The earlier interval calculation used $A$ for a different reading. The [record of the two points](ThermalModeGeometry.lean#L24) includes the measured shell data. Its definition contains no comparison of changes, fitted polynomial, cold threshold or entropy law. The [count theorem](ThermalModeRecord.lean#L24) supplies the points and proves the equations above for the original count measurements.

### The half shift

The two simultaneous readings of $Z$ give $pq=6YB=6(Y-B)=2p-3q$. The [resulting identity](ThermalExcessPair.lean#L24) is

$$
N+2w=3x.
$$

This changes what one can infer from the count shift $v=c/a$. The exact expansion of the measured ratio is

$$
R(v)=\frac{Z_a}{Z_{a+c}}
=1+v(1+3v)x+v(1-2v)w.
$$

For every nonzero shift the [first-mode formula](ThermalHalfShift.lean#L24) $R(v)=1+v(1+3v)x$ holds **exactly when** $2v=1$, equivalently $c+c=a$. The entire contribution from $w$ then vanishes. Its coefficient vanishes at zero too, where every trial already agrees. Some amplitude counts admit no integer half. The theorem tests all available shifts.

[The example](ThermalHalfExample.lean#L24) takes $a=4$, $b=1$, $c=2$. Here $T=1/4$ while the relative shift $v=1/2$ also equals $Q_1$. The distinction matters because the boundary $T=1/2$ itself would exclude positive mode totals. The [closed witness](ThermalModeModel.lean#L23) realizes both count measurements in one relation. The corresponding exact values are

| Counts | $x$ | $w$ | $A$ | $N$ | $Z$ |
|---|---|---|---|---|---|
| $(4,1)$ | $2$ | $3/2$ | $3/2$ | $3$ | $1/12$ |
| $(6,1)$ | $3/2$ | $9/7$ | $11/14$ | $27/14$ | $1/42$ |

The measured ratio is $7/2$ in this example. This selection concerns the stated first-mode formula. A distinct trial law would need its own justification.

### What changes when both quadrances change?

Take two measured geometries at $T>0$ and $T'\ge 0$, write $T'=cT$ and $c+d=1$. Here $d$ measures the relative decrease in the ratio, a different variable from the count shift $v$. [Transporting the two quadrances](ThermalTransport.lean#L24) scales each by $c$. Since quadrance plus spread is one, multiplying the new spread by the old form diagonal [gives](ThermalTransport.lean#L39)

$$
\frac{x}{x'}=1+dp,\qquad \frac{w}{w'}=1+dq.
$$

The [product comparison](ThermalNormalShift.lean#L24) therefore recovers the two coefficients from the geometry,

$$
\frac{N}{N'}=1+dA+d^2G.
$$

The [origin pair](ThermalModeGeometry.lean#L34) has $T'=0$, $A'=G'=0$ and $N'=1$. It supplies the algebraic endpoint $d=1$ without declaring zero an allowed ratio of positive counts. This endpoint and **any distinct positive second ratio** [determine $A,G$ uniquely](ThermalNormalFit.lean#L24) among normalized quadratic fits. The geometric law at arbitrary $d$ was derived before this uniqueness test.

Write $C=px'+qw'$. The [finite change theorem](ThermalVariation.lean#L24) gives

$$
\begin{aligned}
A-A'&=dC,\\
J&=C+A'=xx'+ww'-2>0,\\
TA-T'A'&=(T-T')J.
\end{aligned}
$$

Both $A$ and $N$ rise strictly with $T$ on the measured positive range. The coefficient $J$ is the earlier energy secant with the two unit contributions removed. At equal ratios and the same two points it becomes $px+qw+A=x^2+w^2-2$. The additive change contributes $px+qw$ at this diagonal and the product ratio has first coefficient $A$. This recovers the algebraic response suggested by $A+\log N$. The comparison uses signed differences and exact products. The next question is how the two measurements on a product shell combine across subdivisions.

### One cold test for both coordinates

The [excess identity](ThermalExcessLink.lean#L38) gives $H+2q=3p$ and hence $2A+H=5p$. Whenever the half shift is available this same quantity equals $4R(1/2)-9$. The identity in terms of $A,H,p$ works for all count pairs. For every positive recovered gain $M$,

$$
0<MA<MH<M(2A+H),\qquad
M(2A+H)<1\ \Longleftrightarrow\ 2(1+5M)b<a.
$$

[Equality and the reverse comparison](ThermalGainCut.lean#L24) also agree. Indeed $p/x=2T$ and $x=1+p$, so $5Mp<1$ is equivalent to $(1+5M)p<x$. This gives an exact cutoff. The [cold theorem](ThermalColdPair.lean#L24) constructs the equality case, a count beyond it and the two readings for every larger count. Thus $A$ approaches zero and $N$ approaches one to every recovered count resolution. This statement contains no assumption that counts dominate all scalars. It supplies no time evolution to the origin.

## Adding the product reading

On the two measured modes the proposed entropy is $A+\log N$, where $A$ adds their squared radii and $N$ multiplies their form diagonals. [The interval theorem](ThermalLogarithm.lean#L25) gives the logarithmic part an internal meaning. It uses two readings on the same shell and shows how to combine them under every factorization. No scalar logarithm or complete field enters the construction.

For a [single measured shell](ThermalRadialCell.lean#L23) of diagonal $h$, let $r=h-1$ and $Q=1-1/h$. Take $[Q,r]$ as the initial interval. [RadialBand](ThermalBand.lean#L24) allows outward enlargement and finite sums of intervals when the corresponding diagonals multiply. This choice of which observations to retain is explicit. Its consequences go beyond those two rules.

### A cut at any factor

Write $\mathcal B(h)$ for the resulting family of intervals. For every measured $h,k$, Lean proves the [exact identity](ThermalBandCut.lean#L55)

$$
\mathcal B(hk)=
\{\,[a+c,b+d]\mid [a,b]\in\mathcal B(h),\ [c,d]\in\mathcal B(k)\,\}.
$$

Joining the two intervals gives one direction. The converse must work even when the original subdivision never used this cut. For a single cell, the [product identities](ThermalCellProduct.lean#L24) give

$$
Q(hk)+Q(h)Q(k)=Q(h)+Q(k),\qquad
r(hk)=r(h)+r(k)+r(h)r(k).
$$

Both correction terms are nonnegative. One can absorb the difference into an outward enlargement on the second factor. For a join, compare the requested cut with the existing cut. [Their quotient in order](ThermalCutPosition.lean#L42) is another measured diagonal. Split the appropriate part and rejoin the rest. The unit handles coincident cuts.

This proves [overlap](ThermalBandCut.lean#L68) for any two intervals on the same diagonal, including unrelated subdivisions of different lengths. The proof uses the cut identity before any estimates of precision. For any proposed scalar relation that splits across every measured product, [testing against every direct cell](ThermalScalarTest.lean#L25) is equivalent to testing against every interval. This comparison does not postulate such a scalar relation.

### Precision from the amplitude

The original amplitude supplies [a unique positive measured factor](ThermalBisection.lean#L40) whose square is the given diagonal. The width $g(h)=r-Q=rQ$ obeys the [exact recurrence](ThermalGapDouble.lean#L40)

$$
g(h^2)=4g(h)+g(h)^2.
$$

By [induction on recovered counts](ThermalRefine.lean#L23), for each count $m$ there is a subdivision of $H$ with width $d$ satisfying $d\le g(H)$ and $md\le g(H)$. For the successor step, use two copies of the previous subdivision at the measured square root. The width doubles and the original gap grows by at least a factor of four.

At a mode count $a>2b$, [the exact identities](ThermalModePrecision.lean#L24) $x(a-2b)=a$ and $N+2W=3x$ give $N<3a$. Here $a-2b$ is a positive count, hence at least one. Applying refinement at count $3am$ and cancelling $3a$ gives [an interval with $md<1$](ThermalPrecision.lean#L23) for every count $m$. We never assume that counts dominate arbitrary scalar rows.

### What the entropy intervals determine

[EntropyBand](ThermalPrecision.lean#L44) adds $A$ to both endpoints of each interval for $N$. Translation preserves overlap and width. If two scalars pass all the interval tests, their difference in either order is [smaller than one unit at every count precision](ThermalScalarTest.lean#L50). This leaves open whether a single scalar row realizes all the tests and whether the count tests separate all scalar rows.

The [origin](ThermalLogExample.lean#L22) gives $[0,0]$. The [closed example](ThermalLogModel.lean#L23) also supplies a mode with positive $A$ at $(a,b)=(3,1)$ on the same tables. At every positive count resolution $M$, [the direct entropy interval](ThermalEntropyCold.lean#L24) satisfies

$$
0<A+1-1/N\le A+N-1<1/M
\quad\text{whenever}\quad a\ge 2(1+5M)b.
$$

The upper endpoint is $A+H$, with $H=N-1$. Even at equality in the cutoff, $M(2A+H)=1$ and $A>0$, so the interval already fits strictly below $1/M$. This is a sufficient test for that interval. The exact cutoff belongs to the joint reading $2A+H$.

## Energy changes at both endpoints

The [finite comparison theorem](ThermalEnergyLaws.lean#L25) answers a question left open by the interval construction. On the cut supplied by the two measured modes, can we shift both endpoints by some other amount or change their common scale and still reproduce the measured energy change? **Both the shift and the scale are determined.** The precise class of trials and the role of the cut matter.

Write $T>S\ge 0$ for two recovered ratios. The warmer state has diagonals $x,w$, excess $A=x+w-2$ and product $N=xw$. The cooler state has diagonals $y,z$, excess $B=y+z-2$ and product $R=yz$. These names describe their order. No transition between them is assumed. Put

$$
h=T-S,\qquad d=A-B,\qquad g=TA-SB.
$$

The [previous variation theorem](ThermalVariation.lean#L24) supplies a strictly positive $g$ independently of any entropy intervals. The original reading is $T(2+A)$, so $TA$ is its value after removing the two unit contributions.

### What the two quotient shells measure

[Transport through the two spreads](ThermalModeQuotient.lean#L25) constructs actual shells with diagonals $f_1=x/y$ and $f_2=w/z$. Write $Q$ for the sum of their quadrances and $P$ for the sum of their squared radii. The [two measurements](ThermalModeCut.lean#L24) satisfy

$$
F=f_1 f_2=N/R,\qquad SQ=hB,\qquad TP=hA.
$$

The first mode, for example, gives $T(f_1-1)=h(x-1)$ and $S(1-1/f_1)=h(y-1)$. The second calculation uses the same $h$. Thus the two evaluations of the [change](ThermalChangeParts.lean#L23) give

$$
\boxed{g=Td+SQ=Sd+TP.}
$$

The products, the interval $[Q,P]$ and both equalities refer to the same two cells. Reading the single shell $F$ directly changes the sums by the two product terms from the previous section.

### Which choices survive

[EndpointTrial](ThermalEndpointTrial.lean#L23) tests a displacement $D$, common scale $c$ and output $v$ by asking whether $TD+c(SQ)=SD+c(TP)=v$. No positivity restriction is imposed on the trial. The [complete family](ThermalEndpointTrial.lean#L30) is

$$
D=cd,\qquad v=cg.
$$

Indeed subtracting the two measured equalities gives $hd=TP-SQ$. Agreement of the trial gives $hD=c(TP-SQ)$. Cancelling the nonzero step gives $D=cd$, and either evaluation gives $v=cg$. Conversely every such simultaneous rescaling gives agreement. [Matching the measured change](ThermalEndpointTrial.lean#L60) imposes $v=g$. Since $g>0$, this forces $c=1$ and $D=d$.

[At the origin](ThermalLawSample.lean#L45), $S=B=0$ and $R=1$. The same test fixes the absolute shift to $A$ and the scale to one. It uses no division by $S$. At coincident ratios the step and change vanish, so this argument cannot fix the scale.

### Raw and normalized readings

The [direct translated interval](ThermalFiniteLaws.lean#L25) for the change is $[d+Q,d+P]$. Its two deviations from reproducing $g$ at the respective endpoints are [exactly](ThermalChangeParts.lean#L41)

$$
T(d+Q)-g=hQ,\qquad g-S(d+P)=hP.
$$

For $S>0$, the ratio $C=T/S$ is itself a measured diagonal. [Restore one factor](ThermalRestoreUnit.lean#L24) on each mode, giving $Cf_1,Cf_2$. If their quadrances sum to $Q_0$ and their squared radii sum to $P_0$, [the two copies together](ThermalRestorePair.lean#L24) yield

$$
TQ_0=SQ+2h,\qquad SP_0=TP+2h.
$$

The [raw energy theorem](ThermalRawEndpoints.lean#L24) now gives the exact endpoint law

$$
\boxed{T(2+A)-S(2+B)=g+2h=T(d+Q_0)=S(d+P_0).}
$$

The raw product is $C^2F$. Its translated intervals are exactly the sums of the normalized change intervals and the unshifted intervals of $C^2$. The raw measurements also fix $D=d$ and $c=1$ against the raw change. The common term $2h$ was derived by restoring two measured factors. This is a finite comparison. It requires neither a derivative nor the physical interpretation of energy.

### Strict order on the count ratios

For the family $\mathcal E(A,N)$ of translated intervals, [cutting the product](ThermalEntropyCut.lean#L24) gives

$$
\mathcal E(A,N)=\mathcal E(d,F)+\mathcal E(B,R).
$$

The sum on the right adds lower endpoints and upper endpoints separately. The change has a strictly positive direct lower reading $d+Q$. Overlap at $F$ and $R$ then [rules out a reversed separation](ThermalEntropyOrder.lean#L24) for any two subdivisions. Every cooler lower endpoint lies strictly below every warmer upper endpoint.

There also exist [strictly separated readings](ThermalEntropyOrder.lean#L39) for every ordered pair of positive count ratios supplied by the theorem. The [count construction](ThermalLawSample.lean#L25) supplies precision at the warmer product. For $T=b/a$ and $S=b'/a'$, the recovered count $m=aa'$ satisfies $mh\ge1$ since $a'b-ab'$ is a positive count. Further, [the first cooler radius](ThermalCountStep.lean#L53) exceeds $S$, giving $B>S$ and hence $Q>h$. [Transfer precision](ThermalEntropyCut.lean#L50) to the cooler factor, and take a cooler interval of width below $1/m$. Adding the direct change interval gives a warmer interval whose lower endpoint exceeds the cooler upper endpoint. This establishes order without a scalar completion or an evolution rule.

### A nonzero example

The [closed example](ThermalEnergyModel.lean#L23) uses the origin and the two count pairs $(3,1)$ and $(4,1)$ on one pair of tables. Here is the [exact rational calculation](test_thermal.py) for those counts.

| Reading | Value |
| --- | --- |
| $T,S$ | $1/3,\ 1/4$ |
| $A,B$ | $14/5,\ 3/2$ |
| $N,R$ | $27/5,\ 3$ |
| Quotient diagonals | $3/2,\ 6/5$ |
| Normalized change interval | $[9/5,2]$ |
| Normalized energy change | $67/120$ |
| Raw change interval | $[87/40,29/10]$ |
| Raw energy change | $29/40$ |

The normalized calibration is exact on the measured two-mode cut. The next question is whether some other subdivision, tested against the same two changes, could reproduce both. The proof above keeps the cut fixed while allowing both the displacement and scale to vary. It does not classify arbitrary observables or identify a physical multiplicity.

### Testing the number of factors

The [selection theorem](ThermalFactorSelection.lean#L25) asks whether products of any finite length can give the same two readings. At every recovered unit and every positive count pair $a>2b$, the [measurements](ThermalFactorReadings.lean#L24) give
$$
A=Z_a/Z_{2a},\qquad B=Z_a/Z_{3a}.
$$

Here $A,B$ denote the two ratios just in this section. The original measurements also supply two distinct form diagonals $x,w$. Their order is [forced](ThermalFactorProbe.lean#L24) by $xw+2w=3x$. With $w=1+q$ we get $2x-2w=xq>0$.

[ShellProduct](ThermalFactor.lean#L29) starts from count zero and readings $(1,1)$. Each step takes any measured form diagonal $t$ and multiplies the readings by $(1+t,1+2t)$, advancing the recovered count by one. The same diagonal is used for both readings. The least relation closed under these operations uses no external list or natural number. It includes the empty product, repeated factors and the diagonal of the origin.

The theorem tests **every restriction on the names of the factors**. For any predicate $P$ and proposed length $n$, there is a product using only names satisfying $P$ that gives both $A,B$ if and only if

1. $n$ has the row of two,
2. $P$ admits a representative of $x$, and
3. $P$ admits a representative of $w$.

In particular, the two rows suffice and omitting either row makes reproduction impossible. The proof [constructs the product](ThermalFactorTest.lean#L23) even when the permitted representatives differ from the original names. The general theorem supplies the example $(a,b)=(3,1)$ in every admitted relation. The [closed instance](ThermalFactorModel.lean#L23) realizes it on the constructed carrier.

#### How the two readings determine the count

For any intermediate product write $d=A-1$, $\ell=B-A$, $2N=\ell-d$. The [step identity](ThermalFactorStep.lean#L24) gives
$$
d'=d+tA,\qquad N'=N+t\ell.
$$

For zero or one factor $N=0$. For two form diagonals $x,y$ the [two fits](ThermalFactorPair.lean#L30) give $N=xy\ge1$ and $d=N+x+y>N+1$. In particular $d\le3N$ because $xy$ dominates both $x$ and $y$.

Put $1+g=2N$, so $A+g=\ell$. Since the next factor is one plus a squared radius, $tA+g\le t\ell$. This [unit correction](ThermalFactorSurplus.lean#L30) gives
$$
d'=d+tA\le N+1+g+tA\le N'+1.
$$

Thus a third factor forces $d'\le N'+1$ and $N'\ge1$. Together these imply $d'\le3N'$, so the argument [repeats at every further step](ThermalFactorSurplus.lean#L78). The [count proof](ThermalFactorCount.lean#L60) now rules out all lengths other than two. This comparison also covers the boundary case of three unit factors.

Only after fixing the count does the [recovery proof](ThermalFactorRecover.lean#L24) use uniqueness of the quadratic coefficients and the earlier [unordered splitting result](../RHRepeatUnordered.lean#L34). Both the sum $d-N$ and product $N$ are fixed, which determines the individual rows up to order. The energy $U=T(x+w)$ in the original measurement uses this same sum.

#### Why the geometric restriction matters

At $T=1/4$ the pair $(2,3/2)$ and the triple $(7/2,1/4,1/3)$ both give $A=15/2$ and $B=20$. At the third repetition they give $77/2$ and $161/4$ respectively. Two entries of the triple are below the unit. Positivity alone therefore leaves a genuine ambiguity at two repetitions.

For unrestricted positive coefficients there is a separate algebraic test. Write $R_j=\prod_i(1+j x_i)$ with $R_0=1$ and take the first three forward differences at zero. Appending $t$ changes them to
$$
D_1+t(1+D_1),\qquad D_2+2t(D_2+D_1),\qquad D_3+3t(D_3+D_2).
$$

All start at zero. The first becomes positive at the first factor, the second at the second and the third at the third. Once positive, each stays positive. Consequently $D_2>0$ and $D_3=0$ characterize two factors in this larger class. This three-reading calculation has [exact rational tests](test_thermal.py). The Lean theorem uses two readings and the measured form diagonals.

The product comparison selects the shell factors within this class. It leaves open why a physical multiplicity must be represented by such a product, and whether a different subdivision can preserve the two energy changes alone.

## Physical scope

The formula for the response accords with the paper's convention that the origin amplitude is the exponential of minus the contrast, and inverse temperature is $a/b$. The Lean statement needs no exponential, logarithm or real completion. It classifies the decay of this specific response for positive count ratios. It supplies no rule identifying a physical temperature of an individual state.

The radial weight theorem gives an additive reading of finite measured intervals. The measured response has a least upper value across diagonal outputs exactly for $2T<1$. On a unit interval in squared radius, adding $1/6$ to the weight gives the number of ordered projection reports at the lower count shell. The [two-sphere comparison](UNIT-PARTITION.md) derives those reports from an exact partition and shows that any bounded set of count codes loses distinctions visible on the full positive shell. It remains to show which reports distinguish physical states and how the response total relates to a physical partition function. Decay alone does not establish convergence of a partition function. The order of the measured count ratios gives no transition rule. [Retaining all evaluated rows](#repetition-and-exact-return) gives strict growth from every attained peak. The [largest fitting ratios](RETAINED-MODES.md) have strictly ordered entropy readings, while the earlier ratios remain available. The [nearest contact](CONTACT-COOLING.md) supplies a unique inner measurement whose ratio and energy decrease. The [joint reading](COUPLED-ENTROPY.md) has increasing entropy intervals and strictly increasing energy sums. Neither unweighted energy sum can be a conserved total under retention. [The weighted conservation result](SPREAD-BALANCE.md) uses the product of the second forms together with both spread-weighted energies. [Taking outputs alone](CELL-REPLACEMENT.md) reproduces the shifted stages. The [two tables alone](PAIRED-RETURN.md) attain the same least nonempty closed collection. The [measured exchange](MEASURED-ENERGY.md) decomposes the change in the raw sum into the gain and loss on the two sides. [The comparison of both products](SHELL-TOTALS.md) rules out identifying either directly with a finite count at every stage. [Saturation](SATURATION.md) excludes a nonconstant cycle of the retained collections. A single blank forces strict growth even without a peak. [Paired evaluation alone](FINITE-RETURNS.md) also excludes every finite cycle of distinct collections. The contact energy stays positive at every finite retained stage. Physical multiplicity, the choice of physical temperature and entropy, a required evolution, and any physical mechanism for a freeze or reset remain open.

## Checking the result

The [replay log](../verification/thermodynamics/replay.txt) covers a fresh build of 682 source files, including 617 in this package. The independent replay without natural numbers checks 4,557 declarations including 3,865 theorems. The full replay checks 7,858 declarations including 6,352 theorems and the constructed examples. All 1,075 theorems and 116 definitions in this package have empty axiom lists.

The replay uses one guarded Lean process at a time with allocation and resident memory each limited to 9,536 MiB. The largest resident sample in this replay was 1,206,368 KiB. The fresh inventory preserves all 7,830 earlier declaration records and all 6,326 earlier theorem records. The guard stopped eight attempts when resident memory could not be read. Each affected module passed on a guarded retry.

The [unit comparison](ThermalAccumulation.lean#L55) reaches 3,405 declarations including 2,831 theorems. The audit checks for the width recurrence, its unique reading at the identity, both evaluations and the mixed product law. It rejects a dependency on the previous discrete balance, convergence, decay or the separate direct comparison theorem. Both comparisons use the recovered ratio theorem.

The [radial weight theorem](ThermalWeights.lean#L49) reaches 3,434 declarations including 2,858 theorems. Its audit requires the signed coefficients, square identity, two orders, common transfer, quotient construction, endpoint test and positive interior cut. It rejects use of the previous sum, convergence, decay and temperature tests, as well as the earlier public conclusions. Both branches use the measured widths directly.

The [repetition theorem](ThermalRepetition.lean#L25) reaches 3,422 declarations including 2,846 theorems. The audit separates the shift calculation from the coefficient fits and the signed change from both. It checks that the closed example uses the same general theorem.

The [mode geometry theorem](ThermalGeometry.lean#L25) reaches 3,443 declarations including 2,866 theorems. The audit requires both measured shells, the comparison of the two quadrances, the nonzero half shift, the cold cutoff and the variation theorem. It checks that the variation argument is independent of the count fit and the earlier energy secant. It also checks that transport precedes uniqueness.

The [interval theorem](ThermalLogarithm.lean#L25) reaches 3,478 declarations including 2,897 theorems. The audit checks that composition and overlap are independent of mode counts and precision, that refinement uses the measured square root, and that the count ceiling comes from the same modes.

The [finite energy theorem](ThermalEnergyLaws.lean#L25) reaches 3,498 declarations including 2,916 theorems. The audit checks the uncalibrated family separately from its calibration, the two measured endpoint equations independently of count precision, and the two restored factors and the strict separation argument.

The [factor selection theorem](ThermalFactorSelection.lean#L25) reaches 3,471 declarations including 2,888 theorems. The audit checks that measurements precede the product test, the count is derived independently of unordered splitting, and construction is independent of uniqueness. The saved fingerprints now include all 18 directly imported local source files outside the build list.

The [interval comparison](ThermalIntervalReweighting.lean#L25) reaches 3,468 declarations including 2,889 theorems. Its audit checks the separate paths from the count recurrence to the two comparisons. It also checks that the raw weight and weighted increment share both endpoints, that the diagonal product is recovered independently of the losses, and that the measured coefficients are obtained independently of the comparisons.

The [selection proof](ThermalIntervalSelection.lean#L26) reaches 3,508 declarations including 2,922 theorems. The audit separates the recovery of the two unknowns from the upper comparison, checks the two evaluations and the origin of the ratio test, and requires both counterexamples. It checks all eight report and trial definitions directly.

The [output theorem](ThermalOutputTotal.lean#L24) reaches 3,518 declarations including 2,931 theorems. The audit requires an actual emitted point beyond the scalar cutoff, the remainder identity and the order argument. It excludes the fixed-step convergence theorem and tests the definition of an emitted loss directly.

The [retained evaluation proof](ThermalRetainedEvaluation.lean#L25) reaches 3,413 declarations including 2,841 theorems. Its audit requires the comparisons from both faces, the stationary reading and the action on the scalar pairing. It checks that the iteration itself does not require a peak or a growth law. The general peak argument is independent of finiteness. The [closed example](ThermalRetainedModel.lean#L22) instantiates the same theorem at the blank.

The [mode comparison on retained rows](ThermalRetainedModes.lean#L27) reaches 3,618 declarations including 3,023 theorems. The audit checks the definitions of the two size tests, the construction of the maximum independently of decay and iteration, and the strict weight comparison independently of a choice of ratio. It requires both energy changes and the entropy comparison on actual continuations. The [closed model](ThermalRetainedModesModel.lean#L24) realizes two successive observations.

The [nearest contact theorem](ThermalContactCooling.lean#L30) reaches 3,580 declarations including 2,989 theorems. The audit checks that the contact minimum is derived before introducing the metric or iteration, that the reciprocal mode fit is independent of the iteration, and that the response identity uses the actual denominator. It checks the ratio exchange and both energy and entropy comparisons on later collections. The [closed example](ThermalContactCoolingModel.lean#L24) exhibits two positive stages of the same solution.

The [joint entropy proof](ThermalCoupledReturn.lean#L28) reaches 3,581 declarations including 2,990 theorems. Its audit checks that reciprocity fixes the two ratios independently of the contact construction and that the spreads fix the product equations before any order comparison. The separation of the direct intervals must use a retained diagonal independently of the general entropy order theorem. The [closed example](ThermalCoupledModel.lean#L24) gives two collections with a strict gap and equal positive energy increments.

The [shell total comparison](ThermalMassReturn.lean#L26) reaches 3,716 declarations including 3,111 theorems. Its audit checks that the product formula comes from the measured modes before the least upper value comparison, that one emitted point supplies both measurements and that the quotient calculation is independent of the normalized entropy order. It requires the divisibility argument independently of retention and checks that the stage theorem uses it together with the retained peak. The [closed example](ThermalMassModel.lean#L24) realizes the finite observation and both strict orders.

The [radial density theorem](ThermalDensityReturn.lean#L27) reaches 3,454 declarations including 2,876 theorems. The audit checks the two width identities before the weight enters, the construction of a separating shell independently of the interval test, and the separate proofs by composition and metric measurements. The [closed example](ThermalDensityModel.lean#L23) supplies a lower interval that excludes the bare curvature and an upper interval at the same point.

The [total criterion](ThermalCutReturn.lean#L26) reaches 3,566 declarations including 2,975 theorems. The audit checks that the reference report comes from a step and its square and that the upper bound argument uses the actual next output. It checks unboundedness independently of composition and the explicit example independently of the total criterion. The [closed model](ThermalCutModel.lean#L23) exhibits the three regimes together.

The [blank row theorem](ThermalBlankReturn.lean) identifies the shell total cutoff after adding a trial ratio to the peak ratio. The audit excludes both the mode fit and the shell total from the proof of the blank multiplicities. The [closed example](ThermalBlankModel.lean) realizes zero, one and multiple blank rows in two successive collections.

The [saturation theorem](ThermalSaturationReturn.lean#L29) derives the count test independently from the point response and from contact. Its audit checks these two paths separately. It also checks that the closure proof for reached rows uses neither a peak nor growth, and that the contact obstruction for the full label set comes from the recovered plane. The [example](ThermalSaturationModel.lean#L24) puts a finite single blank and the split on its closure in the same solution.

The [two-interval comparison](ThermalPoolReturn.lean#L25) reaches 3,518 declarations including 2,932 theorems. It combines the raw and weighted measurements with the two product identities. The audit checks that the measurements are obtained independently of the rule for reporting them and that the uniqueness proof uses no entropy comparison. The [closed example](ThermalPoolModel.lean#L23) starts at the origin with two unit steps at counts four and one.

The [passage theorem](ThermalPassageReturn.lean#L26) compares consecutive collections. It reaches 3,677 declarations including 3,067 theorems. The audit checks that interval measurements can be made at the specified endpoints independently of retention, that the reciprocal identity is independent of the blank test, and that the ordering of stages needs no peak. It checks the count and the jump separately before testing them with the measured mass fractions. The [closed example](ThermalPassageModel.lean#L23) realizes the first such passage.

The [label and feedback theorem](ThermalFeedbackReturn.lean#L27) reaches 3,624 declarations including 3,025 theorems. The audit checks that each [alternative first equation](RETURN-LABELS.md) recovers the blank independently of selection, that the skew criterion uses no retention, and that the crossed contacts and entropy intervals arise together. The [closed example](ThermalFeedbackModel.lean#L24) includes the actual labels and both crossed tests.

The [order theorem](ThermalOrderReturn.lean#L26) reaches 3,614 declarations including 3,017 theorems. The audit checks that the unanswered contact test precedes mode fitting, that the signed scale law is independent of retention, and that direct entropy separation is proved independently of both tests. The [closed example](ThermalOrderModel.lean#L24) measures the first two counts separately on one solution.

The [successor theorem](ThermalSuccessorReturn.lean#L27) reaches 3,629 declarations including 3,034 theorems. The audit separates the single-shell test from retention, checks the predecessor criterion without counting observations, and checks both directions of the dependency separation between the ratio and interval arguments. The [closed example](ThermalSuccessorModel.lean#L25) gives two consecutive observations alongside reports that discard every old row.

The [cell replacement theorem](ThermalCellReturn.lean#L26) reaches 3,659 declarations including 3,059 theorems. The audit checks that the old rows reappear and a new test succeeds without using any retention theorem. It checks the recovery of arbitrary label collections separately. The [example](ThermalCellModel.lean#L25) realizes both perpendicular outputs and the missing blank at the first observation.

The [partition theorem](ThermalPartitionReturn.lean#L26) reaches 3,606 declarations including 3,011 theorems. The audit separates the two calibrated totals from the comparison of the forms and checks that both energy identities refer to one quotient. The [example](ThermalPartitionModel.lean#L23) realizes the ratios $1/3$ and $1/4$.

The [exchange theorem](ThermalExchangeReturn.lean#L26) reaches 3,774 declarations including 3,162 theorems. The audit checks that both totals come from the measured observations, that the two responses share a single step and that the energy difference is obtained by cancellation. The [example](ThermalExchangeModel.lean#L23) realizes the opposing changes starting with one unit row.

The [paired evaluation theorem](ThermalPairedReturn.lean#L26) reaches 3,682 declarations including 3,078 theorems. The audit checks the two inverse shifts, realization on the same spheres, production of the blank without a contact clause, and reproduction of the old answers before comparing with retention. The [example](ThermalPairedModel.lean#L23) exhibits the blank on the third evaluation after its absence on the first.

The [contact energy theorem](ThermalEnergyPrecision.lean#L25) reaches 3,661 declarations including 3,056 theorems. The audit checks the measured total before using a history and the count comparison before the precision estimate. The [example](ThermalEnergyPrecisionModel.lean#L23) gives a positive energy strictly below one at the first positive observation.

The [energy threshold theorem](ThermalGainsReturn.lean#L26) reaches 3,682 declarations including 3,075 theorems. The audit checks that the energy comes from the measured diagonals before the tests at a given precision. The [example](ThermalGainsModel.lean#L24) distinguishes the unit from the origin.

The [finite return theorem](ThermalPeriodReturn.lean#L26) reaches 3,786 declarations including 3,169 theorems. The audit requires both routes for reproducing compact cells. It excludes retention, a peak and scalar cofinality from the proof that every finite return is fixed. The [example](ThermalPeriodModel.lean#L23) exhibits a fixed collection and strictly positive contact energy on the same solution.

The [change of row](ThermalMovingLabel.lean#L28) and its [observable version](ThermalMovingLabel.lean#L48) are equivalences of inputs. Together they reach 68 declarations including 32 theorems. Their dependency check excludes the local reading equation, the selected tables, multiplication and the constructed model.

The [two direction tests](ThermalLocalSplit.lean#L26) reach 68 declarations including 32 theorems. The checker requires a witness for a direction on which a live row is silent. This witness uses only the projection link and the changed entry. The two equivalences use the first return and exclude the second equation, selection, arithmetic and the constructed model.

The [projection theorem](ThermalCensusReturn.lean#L26) reaches 3,569 declarations including 2,969 theorems. It uses [division with remainder](../RHRound.lean#L18) and [the existing band cells](../RHBandGrid.lean#L19). The audit excludes a distinct-name requirement on the axis and checks that the matching cells are realized independently of the indexing formula. The [example](ThermalCensusModel.lean#L24) exhibits four reports on the unit shell and the count recovered from the first positive retained observation.

The [comparison with measured weight](ThermalCensusWeight.lean#L27) reaches 3,543 declarations including 2,950 theorems. The audit checks that each spacing test is independent of the count definition and that the four entropy readings supply the correction independently. The [example](ThermalCensusWeightModel.lean#L24) exhibits a positive weight strictly between counts.

The [unit partition theorem](ThermalSpanReturn.lean#L23) reaches 3,523 declarations including 2,929 theorems. The audit checks the perpendicular measurements and the proof that the cover forces each starting row before using counts. It keeps the two fitted ratios independent of enumeration. The [example](ThermalSpanModel.lean#L22) exhibits the partition at the unit and the obstruction at half the unit.

The [peak report theorem](ThermalSpanReports.lean#L23) reaches 3,568 declarations including 2,965 theorems. The audit checks the test over the full sphere before the obstruction to bounded count codes. The separate code for the partition must work independently of that obstruction. The [example](ThermalSpanReportsModel.lean#L22) verifies both results and the next partition on one solution.

The [comparison of the two orders](ThermalDualPartition.lean#L24) reaches 3,567 declarations including 2,970 theorems. The audit checks the condition for separate covers without a count bound or a history. It checks the contact and the first observation separately before identifying the cut. The [example](ThermalDualPartitionModel.lean#L21) realizes the two different outcomes at the first two positive observations.

The [tally comparison](ThermalTallyReturn.lean#L22) reaches 3,485 declarations including 2,891 theorems. The audit separates uniqueness at the reference from the proof that the measured readings realize it. Both orders are checked before extending to every shell. The [example](ThermalTallyModel.lean#L22) excludes zero corrections and exhibits an interval measured by both methods.

The [resolution theorem](ThermalResolutionReturn.lean#L23) reaches 3,495 declarations including 2,901 theorems. The audit excludes a count or a multiplier in the boundary test and checks the converse from the two tallies independently. The [example](ThermalResolutionModel.lean#L21) reads the half shell at two resolutions.

The [consecutive partitions theorem](ThermalMergeReturn.lean#L24) reaches 3,538 declarations including 2,941 theorems. The audit separates the divisibility and boundary calculations from their realization at consecutive peaks. It checks that the same grid carries both ends of a measured interval. The [example](ThermalMergeModel.lean#L22) exhibits all three partitions.

The [four quadrances theorem](ThermalFourReturn.lean#L23) reaches 3,584 declarations including 2,982 theorems. The audit checks the endpoint difference without using the fitted modes and the mode gaps before introducing a grid. The [example](ThermalFourModel.lean#L21) witnesses the two adjacent contact readings, the four cuts and the entropy shift.

The [counted products theorem](ThermalWindowReturn.lean#L28) reaches 3,728 declarations including 3,108 theorems. The audit checks the count equations before any calibration and excludes the earlier conversion between the products. The [example](ThermalWindowModel.lean#L24) gives the same two ratios on the original grid and at half the step width.

The [cold entropy theorem](ThermalColdLaw.lean#L26) reaches 3,555 declarations including 2,964 theorems. The audit checks scalar temperature control independently of retention and the converse for actual contacts independently of that control. The [example](ThermalColdLawModel.lean#L24) realizes the zero point, a positive threshold and a contact passing the unit test.

The [equilibrium tangent theorem](ThermalTangentReturn.lean#L26) reaches 3,625 declarations including 3,028 theorems. The audit separates the radius measurements from the slope test, checks both sides of the tangent and verifies that the scalar proof is independent of the count sample. The [example](ThermalTangentModel.lean#L23) gives a finite total and actual incoming and outgoing reports.

The [spread balance theorem](ThermalSpreadReturn.lean#L27) reaches 3,598 declarations including 2,998 theorems. The audit separates the census from the unit reproduction test, and the algebraic balance from the ordering and coefficient arguments. The [example](ThermalSpreadModel.lean#L24) distinguishes the coefficient and constant at the first two positive stages.

The [energy endpoint theorem](ThermalExcessReturn.lean#L28) reaches 3,791 declarations including 3,165 theorems. The audit traces the count test, the temperature equation, the scalar precision test and the classification of formal endpoints separately. The [closed example](ThermalExcessModel.lean#L24) exhibits an actual grid and a later observation with less than half the first excess.

The [energy precision theorem](ThermalReturnSelection.lean#L26) reaches 3,838 declarations including 3,216 theorems. The audit checks the measurement before any return, the test on arbitrary returning collections and the comparison with reached rows separately. The [closed example](ThermalReturnModel.lean#L24) exhibits two different readings in one returning collection that resolves every positive gain.

All fifty public results share the input of `polar_select`. The inherited Lean kernel rules and the prepared proof archive remain part of verification.

Run these checks from the root of the separate copy.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
```

The saved inventory checks compare recorded data and source fingerprints. The tests include exact rational examples and checks on the dependencies of the observable definitions. With the existing base proof data and compiler prepared, run `python3 -B thermodynamics/check_thermal.py --replay` to build in a fresh temporary directory. The single guarded worker checks the input expressions against the original selection in Lean, replays the dependency closure in an empty kernel and rejects a deliberately corrupted proof. The general results exclude built-in natural-number arithmetic. The forty-seven concrete examples use the same constructed model, whose field tower uses natural numbers.
