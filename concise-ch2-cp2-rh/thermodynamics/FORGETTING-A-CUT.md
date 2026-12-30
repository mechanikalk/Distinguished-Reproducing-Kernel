# What changes when one measured cut is forgotten?

Two adjacent intervals give a strict entropy comparison when we retain just their total and report a common density. The [general theorem](ThermalPoolReturn.lean#L25) starts at the same binary relation, positive entry and two return equalities as `polar_select`. It gives the comparison for every count pair $n>2m$ with $m>0$, every starting point and two nonzero steps. It also constructs the example $(n,m)=(4,1)$ at the origin with two unit steps. The [closed instance](ThermalPoolModel.lean#L23) realizes this on one solution.

The question comes from [the earlier paper on entropy under evolution](../../papers/thermodynamics/tex/main.tex#L302). Here the comparison is between two reports of the same measurements. Whether evaluation physically discards any measurement remains open.

## What the boundary tells us

Write $w,v$ for the raw weights of the two intervals, $a,b$ for their weighted increments and $p$ for the amplitude power at the shared endpoint. The [three measured endpoints](ThermalAdjacentWeights.lean) supply both differences from the same cumulative readings. The lower comparison on the first interval and the upper comparison on the second meet at the same $p$. In ordinary scalar notation they give

$$
a/w>p>b/v>0.
$$

The density $f$ of the combined interval satisfies $(w+v)f=a+b$. With $A=wf$ and $B=vf$, [conservation and the boundary inequalities](ThermalPooledMasses.lean#L24) give $A<a$ and $b<B$. No boundary reading $t$ can now satisfy $wt<A$ and $B<vt$. It would require both $t<f$ and $f<t$. This rules out interpreting the combined report as a fresh measurement of the original two intervals with their boundary intact.

## What fixes the combined report?

Conservation alone permits the original unequal readings. The [uniqueness proof](ThermalPoolReports.lean#L60) compares all reporting rules against two tests at fixed weights.

1. Inputs with equal totals give the same possible outputs.
2. A pair already at constant density comes back unchanged, up to equality of rows.

The pair $(A,B)$ has the original total and already has constant density. The first test identifies its outputs with those of $(a,b)$. The second fixes them. [The constructed rule](ThermalPoolReports.lean#L22) satisfies both tests. Applying it twice gives the same result. These tests characterize the report that forgets the cut. The physical choice to forget it is a separate question.

## The strict comparison in the recovered unit

Put $T=a+b$, $\alpha=a/T$, $\beta=b/T$, $x=a/A$ and $y=B/b$. The [normalization proof](ThermalPoolComparison.lean#L51) gives the same $x,y$ before and after division by $T$. Both exceed one. In the earlier paper's notation the difference of normalized entropies after and before erasure would be

$$
\alpha\log x-\beta\log y.
$$

Lean uses [measured bands](ThermalBand.lean#L24) directly. Their single-cell endpoints for a factor $h$ are the quadrance $q(h)=1-1/h$ and squared radius $r(h)=h-1$. The [first endpoints tie](ThermalPoolTie.lean#L52) exactly,

$$
\alpha q(x)=\frac{a-A}{T}=\frac{B-b}{T}=\beta r(y).
$$

Read $x=cd$ and $y=gh$ on measured cells. The [two product identities](ThermalPoolProducts.lean#L24) give the entire gap between the new lower endpoint on the first side and upper endpoint on the second,

$$
\alpha\big(q(c)+q(d)\big)-\beta\big(r(g)+r(h)\big)
=\alpha q(c)q(d)+\beta r(g)r(h).
$$

Both terms are nonnegative. Either pair of factors strictly above one gives a positive gap. A [measured square root](ThermalPoolRefine.lean#L31) splits the first ratio strictly, and the second admits the unit split $1\cdot y$. Thus a separating pair of bands exists. By [overlap](ThermalPoolGain.lean#L47), every upper endpoint for the first weighted term exceeds every lower endpoint for the second. Wider bands can still overlap. This proof requires no scalar logarithm, limiting sequence or transition law.

## An exact example

Use the form diagonals $1,2,4$ at counts $(4,1)$. The cumulative raw and weighted readings in the recovered unit are

$$
W(h)=\frac{(h-1)^2(2h+1)}6,\qquad
M(h)=\frac{1-h^{-3}}3-\frac{1-h^{-4}}4.
$$

| Interval | Raw weight | Weighted increment | Mass at the common density |
| --- | ---: | ---: | ---: |
| $[1,2]$ | $5/6$ | $176/3072$ | $15/3072$ |
| $[2,4]$ | $38/3$ | $67/3072$ | $228/3072$ |

Here $f=3/512$, $x=176/15$ and $y=228/67$. For $c=2$ and $d=88/15$, the normalized lower endpoint of the gain is $73/243$. The [exact rational tests](test_thermal.py#L881) vary all three endpoints and both splits, including the case where neither side improves. These numerical values illustrate the general comparison. Lean constructs the unit steps and proves the strict inequality symbolically.
