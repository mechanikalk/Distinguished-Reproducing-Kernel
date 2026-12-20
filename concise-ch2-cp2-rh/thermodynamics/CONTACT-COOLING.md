# The nearest contact cools as the retained collection grows

The [public theorem](ThermalContactCooling.lean#L30) uses the same positive entry and two return equalities as [polar_select](../polarization/RHPolarSelection.lean#L46). It works at every recovered unit. The [earlier calculation](RETAINED-MODES.md) measured the largest squared radius of the retained rows. Here we ask the original relation $Q$ a second question.

> Of all points in contact with at least one retained row, which is nearest the origin?

The answer is unique up to row agreement. It is the metric determinant at the input that produced the outermost row. As the outer radius grows, the nearest contact moves inward. The two measured ratios change by exactly equal amounts in opposite directions.

## How the relation selects the inner point

Start from the blank and [retain the previous rows and all outputs of both matched tables](README.md#what-changes-when-every-cell-is-retained). After a positive number of evaluations, call the collection $V$ and its outermost row $d$. If the previous peak had squared radius $r$, then $d=(1+r)^3$ is positive, with squared radius $m=d^2$. Different representatives of the outermost row can have different names.

[NearestContact](ThermalNearestContact.lean#L23) compares the squared radii of all $z$ for which some $y$ in $V$ satisfies $Q(y,z)$. It does not require $z$ to be retained or aligned with the unit. There is no metric, temperature formula or reciprocal in this definition.

At a contact the [pairing is the unit](ThermalContactCell.lean#L22). With $i$ and $t$ the squared radii of $y,z$, the [pairing inequality](ThermalContactFloor.lean#L50) gives

$$
1\le it\le mt.
$$

The [metric calculation](ThermalContactStep.lean#L25) supplies a point $\mu$ with $d\mu=1$. Its squared radius $p=\mu^2$ satisfies $mp=1$. It touches $d$ and attains the least possible radius. Equality in the comparison forces $i=m$, so the touching input has row $d$. To [resolve the remaining tie](ThermalContactFloor.lean#L24), use $pd=\mu$. If $z$ touches $d$ and has squared radius $p$, the pairing of $\mu$ with $z$ equals $p$ as well. Equality in the pairing inequality aligns the two points, and contact with the same $d$ identifies their rows.

Thus the minimum among **all** contacts and the determinant measured at the previous peak agree. That determinant also equals the determinant of the first response and the square of the origin amplitude. The [last evaluation](ThermalRetainedContact.lean#L24) is extracted from the iteration, with no predecessor premise.

## Two measurements at the same count

Use the measured two-mode geometry from the [repetition calculation](README.md#the-two-modes-are-measured-shells). For each radius cap the question is which positive ratio is greatest among those whose two squared radii fit. Apply this test to $m$ and $p$.

The [count construction](ThermalContactFit.lean#L24) uses the same denominator $a=2(1+m)$ for both ratios. Its numerators are the recovered count $m$ and the recovered unit. The [first mode of the inner measurement](ThermalReciprocalCell.lean#L23) has exactly the squared radius of the nearest contact. Its quadrance is the spread of the first outer mode. Hence

$$
T=\frac{m}{2(1+m)},\qquad S=\frac{1}{2(1+m)},\qquad 2T+2S=1.
$$

The ratios are unique as scalar rows. The count representatives need not be unique. Fitting compares radii and does not establish membership of either pair of mode representatives in the collection.

| Evaluations | Peak row $d$ | Nearest contact $\mu$ | Outer ratio $T$ | Contact ratio $S$ |
| --- | --- | --- | --- | --- |
| 1 | $1$ | $1$ | $1/4$ | $1/4$ |
| 2 | $8$ | $1/8$ | $32/65$ | $1/130$ |
| 3 | $65^3$ | $1/65^3$ | $65^6/[2(1+65^6)]$ | $1/[2(1+65^6)]$ |

For [every positive continuation](ThermalContactLater.lean#L26), all old rows remain, yet the new nearest contact touches none of them. Its squared radius is strictly less than that of every contact with an old row. The [same positive difference](ThermalRatioExchange.lean#L23) satisfies $T'-T=S-S'$. The [energy and entropy comparisons](ThermalContactLaws.lean#L25) apply to the two contact measurements. Both calibrated energies fall. There are entropy intervals with the later upper endpoint below the earlier lower endpoint, and no subdivisions separate in the reverse direction. Arbitrary intervals can overlap. On the [outer measurements](ThermalPeakLaws.lean#L24) the orders go the other way. The [closed example](ThermalContactCoolingModel.lean#L24) realizes both changes and both blank readings in the same solution.

## What tends toward zero?

On the contact modes let $A$ be the sum of their squared radii and $H$ the excess of their product diagonal over the unit. The measured identity $2A+H=5p$ now reads

$$
m(2A+H)=5.
$$

For any positive scalar gain $g$, the comparison of $g(2A+H)$ with one is exactly the comparison of $5g$ with $m$, including equality. Both $gA$ and $gH$ are positive and strictly below $g(2A+H)$. Since $m$ is at least the evaluation count, [every positive count gain](ThermalContactPrecision.lean#L25) succeeds by evaluation $5g+1$ and continues to succeed. This gives a sufficient count. At every finite stage the gain $m$ itself still gives five. [Reaching arbitrary scalar precision](ThermalContactCofinal.lean#L24) for the squared contact radius is equivalent to having a recovered count above every positive scalar. That cofinality remains unassumed.

There is a separate [exact response identity](ThermalContactResponse.lean#L26) on **every** point emitted by a compact diagonal. Write $D,J,P,Q_0$ for its diagonal, curvature reading, amplitude and quadrance. At the contact denominator $a=2(1+m)$,

$$
D^m J P^a = Q_0,\qquad
0<m P^a<1,\qquad 0<m J P^a<Q_0<1.
$$

Indeed $P^2D=1$ and $J=DQ_0$. The strict comparisons use $D>2$ at every emitted point, so $D^m>m$. This covers the new peak itself and all earlier diagonal outputs at once. It makes no uniform claim about arbitrary inputs near the origin.

## What returns to the blank?

The [full table identity](ThermalContactCell.lean#L33) gives $L(y,z)=o$ exactly at a contact. Every such cell has the compact reading $K(e,e)$, and $K(o,o)=e$. In particular

$$
L(d,\mu)=o,\qquad K(d,\mu)=K(e,e),\qquad K(o,o)=e.
$$

This route to the blank is available at **every** positive stage, even the first. It cannot pick out a special terminal count by itself. Neither can it be a partner evaluation of two points inside the matched open ball, because no such pair is in contact. The positive finite responses above never vanish.

The iteration and the comparison of the two extremal radii are defined operations. The unique contact, the reciprocal identity, the two complementary ratios and the finite comparisons follow from them with the locked datum. A physical interpretation still needs to identify the evolution, which readings describe physical temperature and entropy, and what could select a transition. A blank cell does not erase the retained rows.

## Reading both changes together

The inner measurement cools while the outer one warms. [The joint proof](COUPLED-ENTROPY.md) gives their combined order. The equations below express the argument in scalar coordinates. The [product cut](ThermalEntropyCut.lean#L24) already combines two entropy readings by adding their displacements and multiplying their product diagonals. What order does that give to this pair?

Write $x_T,w_T$ for the two compact form diagonals of the outer measurement and $x_S,w_S$ for those of the inner. Put $F=x_T x_S$ and $G=w_T w_S$. The [two quadrances](README.md#the-two-modes-are-measured-shells) give $1/x_T=1-2T$ and $1/w_T=1-4T/3$, with the same equations at $S$. Since $T+S=1/2$, adding the respective reciprocals gives $1$ and $4/3$. Multiplying them gives

$$
F=\frac{(1+m)^2}{m},\qquad (3F+4)G=9F.
$$

For $n>m\ge1$, let primes denote the readings at $n$. Subtraction after clearing the positive denominators gives

$$
mn(F'-F)=(n-m)(mn-1),\qquad
(3F+4)(3F'+4)(G'-G)=36(F'-F).
$$

Both products therefore increase strictly. The two inputs to the combined entropy comparison are

$$
A_{\rm pair}=F+\tfrac43 G-4,\qquad N_{\rm pair}=FG.
$$

Both increase. So do the sums of the two calibrated energies. In fact $T x_T=(x_T-1)/2$ and $T w_T=3(w_T-1)/4$, and likewise for $S$. Hence

$$
U_{\rm raw,pair}=\tfrac12 F+G-\tfrac52,\qquad
U_{\rm raw,pair}-U_{\rm norm,pair}=2(T+S)=1.
$$

The two energy changes agree exactly. The [rational test](test_thermal.py) checks these equalities at the first transitions and at nearby radii. [The recovered rows](ThermalCoupledReturn.lean#L28) give the direct interval $[A_{\rm pair}+5/3,2A_{\rm pair}]$. The earlier peak's compact diagonal lies strictly between this interval and the corresponding interval after every positive continuation. Whether the product describes a physical total remains open.

## Entropy of the contact alone

The [cold entropy test](THERMODYNAMIC-LAWS.md#third-law) also controls the normalized entropy measured on the contact side by itself. For each positive recovered count $g$ the direct entropy interval lies strictly inside $(0,1/g)$ at every retained count from $4g+1$ onward. The outer measurement is absent from this interval. The simultaneous increase in [combined entropy](COUPLED-ENTROPY.md) uses all four cells.
