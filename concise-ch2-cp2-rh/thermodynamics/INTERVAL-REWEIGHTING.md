# Reweighting a measured interval

The [interval theorem](ThermalIntervalReweighting.lean#L25) starts at the unchanged input of `polar_select`. Take a measured step other than the identity, from any measured start. If $W_0$ is the raw additive weight of the interval and $W$ is the weighted difference, the two measured endpoint amplitudes $p$ and $pq$ give

$$
pqW_0<W<pW_0.
$$

The [converse](#which-reports-pass-both-tests) uses just the upper channel at the origin and composition. Together they determine both loss readings. Each test on its own admits alternatives. The proof needs no integral, countable sum or external field.

## One shell and its repeated shell

Fix positive counts $a>2b$ and write $n=2b$, $j=3a$, $k=j-3n$, $\ell=j-2n=k+n$. Let $t^2$ be the first form diagonal with $t\ge1$. The repeated shell has diagonal $t^n$. The [two channel readings](ThermalWeightSign.lean#L63) are $R=t^{-k}$ and $S=t^{-\ell}$, and the amplitude factor is $q=t^{-j}$. Negative powers here abbreviate reciprocals of positive powers. The diagonal range admits every such $t$ since $t^2-1$ is nonnegative.

For positive $m$ put $M_m(x)=(x^m-1)/m$ and write $M_{-m}(t)=-M_m(1/t)$. The raw and weighted losses are
$$
\begin{array}{ll}
 A_0=n(M_{3n}(t)-M_{2n}(t)), & F_0=nM_{2n}(t),\\
 A=n(M_{-k}(t)-M_{-\ell}(t)), & F=nM_{-\ell}(t).
\end{array}
$$
These are the existing loss equations with their measured coefficients. For example, $A+F=n(1-R)/k$ and $F=n(1-S)/\ell$.

## A recurrence in the counts

Set $D_m(x)=M_{m+1}(x)-M_m(x)$. Subtracting two consecutive power differences gives the [count recurrence](ThermalMeanRecurrence.lean#L58)
$$
2D_1=(x-1)^2,\qquad (m+2)D_{m+1}=mD_m+(x-1)^2x^m.
$$

For $x>1$, induction gives $2D_m<(x-1)^2x^m$. In the recurrence $2D_{m+1}$ lies strictly between $2D_m$ and $(x-1)^2x^m$, which gives both the induction step and strictly increasing slopes. For $0<x<1$ both comparisons reverse. All slopes stay positive.

Suppose $t>1$. Every slope at $1/t$ is at most $(1-1/t)^2/2$, strictly below every slope at $t$. [Comparing $n$ consecutive slopes](ThermalCompareBlocks.lean#L23) on each side gives $A<A_0$. Also $F/n=-M_\ell(1/t)\le 1-1/t<t-1\le F_0/n$.

For the other endpoint use the [two secants ending at the same count](ThermalLastSecants.lean#L23). Set

$$
S_r=\frac{M_j(t)-M_r(t)}{j-r},\qquad r=2n,3n.
$$

Since the slopes increase strictly, $0<S_{2n}<S_{3n}$. The [exact cancellation](ThermalChordLoss.lean#L54) in the two channels gives
$$
\begin{aligned}
F-qF_0 &= qnj S_{2n},\\
(A+F)-q(A_0+F_0) &= qnj S_{3n}.
\end{aligned}
$$

Subtract the first equality from the second. Their common multiplier is positive, so both differences $A-qA_0$ and $F-qF_0$ are positive. Together the [two comparisons](ThermalIntervalChannels.lean#L41) give $qA_0<A<A_0$ and $qF_0<F<F_0$. At $t=1$ the formulas give zero in all four positions. The strict theorem uses a step off the origin.

## Moving the starting shell

For an inner shell with raw readings $D>0$, $J\ge0$ and amplitude factor $p>0$, the [product of steps](ThermalMixedStep.lean#L23) and [transport of losses](ThermalLossProduct.lean#L57) give
$$
W_0=DA_0+JF_0,\qquad W=p(DA+JF).
$$
The two endpoint amplitudes are $p$ and $pq$. Here $p$ and $q$ are the $a$-th powers of the amplitudes at the original points. The raw shells are the $b$-fold repetitions at those same points. To see why both measurements end at the same shell, let $H$ be its repeated form diagonal and let $R,S$ be the weighted readings. Each step satisfies $HS=R$. The two channels multiply across steps. [Cancelling the positive final $S$](ThermalIntervalJoin.lean#L24) gives $H_{\rm out}=H_{\rm in}H_{\rm step}$.

The [measured comparison](ThermalMeasuredInterval.lean#L25) now computes $W_0$ and $W$ as differences of their respective cumulative readings at those endpoints. The positive coefficient $D$ preserves strict order even when $J=0$. Thus $pqW_0<W<pW_0$. The [closed example](ThermalIntervalModel.lean#L23) uses counts $(a,b)=(3,1)$ and compares the first output with its composition with itself.

## Which reports pass both tests?

The [selection theorem](ThermalIntervalSelection.lean#L26) starts from the same datum as the forward comparison. Fix $a>2b>0$. A [trial report](ThermalChannelReports.lean#L22) is any relation that supplies at least one pair $(I,F)$ at each measured pair $(R,S)$. Write $A+F=I$. The relation need not be a function, give positive outputs or use a formula involving two totals.

Ask two questions of the report.

1. **Composition.** Whenever the two multipliers compose to $(R_1R_2,S_1S_2)$, do all the reported outputs satisfy $I_{12}=I_1+R_1I_2$ and $F_{12}=F_1+S_1F_2$?
2. **Upper comparison.** On every nonidentity step from the origin, does $qA_0\le A\le A_0$ hold with the measured raw upper loss $A_0$? The multiplier is recovered from $qE=R$ for the same repeated shell, with $E>0$. The trial may attain either endpoint. There is no separate test on $F$.

[Both hold exactly when](ThermalReportsIff.lean#L24) every report gives the measured rows
$$
 I=(1-R)Y,\qquad F=(1-S)B,\qquad kY=\ell B=n.
$$
The original solution [supplies those reports](ThermalReportFamily.lean#L24). The question concerns observable rows on the measured inputs. It leaves representative names and values on unobserved inputs free.

### Why composition leaves just two constants

Fix a measured reference with $0<S<R<1$. Compare both orders of its product with a second measured step $(r,s)$. Coverage supplies one output on the product, which is used in both orders. For the first channel,
$$
I+R i=i+r I,\qquad (1-R)i=(1-r)I.
$$
[Dividing at the reference](ThermalCompositionTotals.lean#L24) gives $Y=I/(1-R)$ and hence $i=(1-r)Y$ even for $r=1$. The same calculation supplies $B$ from the other channel. This works for arbitrary output points, since the recovered scalar action can divide a vector by a nonzero scalar. No order on trial totals is needed.

### Why one upper comparison fixes both constants

Use the same step and its [self-composition](ThermalSquareStep.lean#L24). Write $A_2$ for the upper loss on the product. The two ways to group its terms give [two exact identities](ThermalSquareLosses.lean#L24).
$$
\begin{aligned}
 A_2-(1+S)A&=(R-S)(1-R)Y,\\
 A_2-(1+R)A&=(R-S)(1-S)B.
\end{aligned}
$$
Both coefficients on the right are positive. The same identities hold for a second trial, with primes. Thus a comparison between the left sides tests one unknown at a time, using only the two upper readings.

Let $U=A_0$ and $D=A_0(t^2)$. At a nonidentity shell of repeated form diagonal $H>1$ the raw polynomial gives
$$
6U=(H-1)^2(2H+1),\qquad 6D=(H^2-1)^2(2H^2+1).
$$
Since $H^2-1=(H+1)(H-1)$, the [raw loss on the product](ThermalDoubleRaw.lean#L23) satisfies $D>4U$.

Take any positive $r<1$. The [comparison threshold](ThermalRatioGap.lean#L36) is
$$
 p=\frac{1+2r}{2+r},\qquad d=p-r>0,\qquad rp+2d=1 .
$$
A [single measured step](ThermalNearStep.lean#L24) realizes $q^2>p$ and $q>p$. To construct it, put $u=1-(1-p)/(3a+1)$. The mean recurrence gives $u^{3a}\ge 1-3a(1-u)>p$. Realize $1/u$ as the original form diagonal. Its amplitude satisfies $P^2=u^3$, so $q^2=P^{2a}=u^{3a}$. This uses one scalar calculation, with no search over counts.

For $c=1+R$ or $1+S$ set $W=cU$. Then $2W<D$. Both trials lie strictly above $p$ times the raw readings and at most at those readings. In particular
$$
 A_2' > pD \ge rA_2+dD,\qquad
 cA'\le W=rpW+2dW<rcA+2dW.
$$
[Subtracting](ThermalResidualOrder.lean#L24) and cancelling the same positive coefficient gives $Y'>rY$ and $B'>rB$. The two trials can exchange places. Taking $r=1/2$ first makes the competitor positive because the measured totals are positive. If either pair of totals differed, the ratio of the smaller to the larger would [contradict its strict inequality](ThermalTrialUnique.lean#L34). This forces both rows.

### What each test misses

- [The zero assignment](ThermalReportsIff.lean#L45) composes at every measured input. It fails the upper comparison.
- [Keeping the upper reading and allowing any lower one](ThermalFreeLower.lean#L24) passes the comparison. The same measured pair can then report zero or the unit as its lower reading, which violates composition.

The [closed example](ThermalSelectionModel.lean#L22) exhibits both failures and the common solution at counts $(3,1)$. The [exact rational tests](test_thermal.py) exercise the identities and both closed endpoints. The earlier calculation using offsets and scales remains a separate numerical check.

The theorem selects responses within the stated observation scheme. It uses the raw radial weight and amplitude recovered earlier. It does not show that the radial weight counts physical microstates, or that a succession of physical states is forced.
