# When does the shell total exist?

For positive recovered counts $a,b$, let $T$ be the unique scalar row satisfying $aT=b$. At every recovered unit the [total criterion](ThermalCutReturn.lean#L26) gives

$$
\exists Z\ \mathrm{ShellTotal}(a,b,Z)
\quad\Longleftrightarrow\quad 2T<1
\quad\Longleftrightarrow\quad \mathrm{AmplitudeDecay}(a,b).
$$

Here we suppress the two tables and the [calibrated raw coefficients](ThermalUnweighted.lean#L63). The input remains one positive entry and the two return equalities of [polar_select](../polarization/RHPolarSelection.lean#L46). Neither decay nor the existence of a total is supplied.

| Recovered ratio | Conclusion |
| --- | --- |
| $2T<1$ | A positive total exists. Every successful report gives the same scalar row. |
| $2T=1$ | Every proposed upper bound for a successful report can be lowered by a fixed positive amount. There is no least upper value. |
| $2T>1$ | Every positive scalar is exceeded on some actual output. For this conclusion even the comparison at the lower endpoint suffices, given coverage. |

The equality case makes no assumption that the recovered counts eventually exceed every scalar. We therefore keep the claim about the least upper value separate from unboundedness.

## What the test observes

Use the [two existing channel measurements](INTERVAL-REWEIGHTING.md). For an input point $x$ with original kernel diagonal $d$ and amplitude $P$, write

$$
P^2d=1,\qquad v=P^a,\qquad E=d^b=H^3,\qquad R=vE,\qquad S=vH^2,\qquad V=R-S.
$$

Here $H$ is the repeated form diagonal. The raw increment $U$ belongs to the same interval weight that gave the [radial density](RADIAL-DENSITY.md). At a step starting at the origin, $6U=(H-1)^2(2H+1)$.

A report supplies a pair $(I,F)$ at every measured $(R,S)$. Read $A$ from $A+F=I$. The [existing tests](ThermalChannelReports.lean#L28) require the two channel composition equations and $vU\le A\le U$ at each nonidentity input. They allow both endpoints. A report can use more than one representative.

An [emitted reading](ThermalLeastUpper.lean#L23) has an input $x=K(z,z)$ for some $z$. [ShellTotal](ThermalCutTotal.lean#L25) asks whether some covering report passes both tests and whether its emitted readings have exactly the same upper bounds as the proposed total $Z$. This definition contains no specific response formula, sign for $Z$, or count inequality.

## Below the cutoff

The earlier [output proof](ThermalTotalFamily.lean#L24) produces the total and realizes arbitrary scalar precision on actual outputs. The [identification](ThermalCutFinite.lean#L24) applies to all representatives of the raw coefficients. Put $n=2b$, $k=3a-3n$ and $\ell=k+n$. The two mode readings satisfy $kY=n$, $\ell B=n$ and $Z+B=Y$. Thus

$$
Z=\frac{n^2}{k\ell}
 =\frac{1}{(3a/(2b)-3)(3a/(2b)-2)}.
$$

This is the normalization of the recovered radial comparison.

## Why equality is excluded

At $a\le 2b$ the [multiplier comparison](ThermalCutFactors.lean#L25) gives $R\ge1$ and $S<R$ on every strict step. Composition on two steps $x,y$ gives [two expressions](ThermalCutIncrement.lean#L24) for the same change,

$$
A(xy)-A(x) = R_x A_y + V_x F_y = S_x A_y + V_x I_y .
$$

The notation $xy$ denotes a measured product of the channels. It need not be an emitted input.

**First find a positive lower report.** The window controls only $A$. Apply it to a [small measured step](ThermalCutNear.lean#L25) and its square. The auxiliary amplitude $P^{a+2b}$ satisfies $R P^{a+2b}=v^2$. A single observation gives $R<2v^2$ and $d<2$. The raw reading $D$ on the square exceeds $4U$. The [comparison](ThermalCutResidual.lean#L24) yields

$$
 A(x^2)\ge v^2 D> 2R U\ge (1+R)A(x).
$$

Composition gives $A(x^2)-(1+R)A(x)=VF$, so the [same reference step](ThermalCutReference.lean#L28) has $F>0$ and $A>0$. Write $\delta$ for this $A$.

**Then reverse the composition.** Commuting a channel with multiplier $M$ and report $L$ against a reference gives $(M_0-1)L=(M-1)L_0$. At equality $R=1$ and $S<1$. The second channel transfers positivity of $F$. For $a<2b$ the first channel has $R>1$ and transfers positivity of $I$. The [order proof](ThermalCutOther.lean#L25) uses both presentations of the change, together with the positive upper reading. Applying it to the [measured quotient](ThermalCutRise.lean#L27) shows that a larger squared radius always gives a larger difference.

**Return to actual outputs.** For emitted $z$, write $d=K(z,z)$. Then $d>2$. Composing $z$ with the small reference of diagonal $c<2$ gives an intermediate point whose squared radius is below $dc<d^2$. The last number is exactly the squared radius of the next diagonal $d$. The [insertion](ThermalCutInside.lean#L38) and [strict increase](ThermalCutJump.lean#L25) therefore give

$$
A(K(z,z))> A(z)+\delta
$$

for every such $z$, with the same $\delta>0$ throughout a given report. Any upper bound $Z$ can be [lowered to $Z-\delta$](ThermalCutDescent.lean#L38). This proves the obstruction directly without postulating an evolution.

## Strictly above the cutoff

Write $a+g=2b$ with a positive count $g$. [Squaring the multiplier](ThermalCutPower.lean#L23) gives $R^2=d^g$. Emitted kernel diagonals exceed any given scalar. On these inputs $H\ge2$ and the [raw equations](ThermalCutRaw.lean#L24) give $E<12U$. Thus $R<12vU\le12A$. For any positive $m$, choosing an emitted diagonal above $(12m)^2$ [produces an actual $A>m$](ThermalCutUnbounded.lean#L27).

## Three cases on one pair of tables

The [closed example](ThermalCutModel.lean#L23) uses $(a,b)=(3,1),(2,1),(2,3)$. The last case exhibits a report that satisfies both tests everywhere. Here $H=d$, $vH=1$, $R=H^2$ and $S=H$. Take $I=(R-1)/2$ and $F=S-1$. Then

$$
2A=(H-1)^2,\qquad (2H+1)A=3U.
$$

The strict comparisons $3<2H+1<3H$ verify the [window](ThermalCutExampleWindow.lean#L22) away from the origin. The report has arbitrarily large emitted readings. In particular, failure of a total in this example cannot be explained by a lack of reports. At exact equality the universal obstruction leaves existence of a covering report satisfying both tests open.

## Scope

The theorem identifies a sharp threshold for the total of this measured response. The count ratio plays the role of temperature in the earlier thermodynamics paper. Which ratio a physical state must realize, how radial weight counts microscopic states, and whether a physical process follows successive diagonals remain open. The comparison supplies no clock or reset rule.
