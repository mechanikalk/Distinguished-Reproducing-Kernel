# Counting blank rows on a shell

After the first evaluation from the blank, a shell at compact quadrance $1/2$ has exactly one point at which a retained input gives a blank partner reading. After the second evaluation that same shell has at least two such points. The new shell with exactly one is at $1/65$. It had no blanks before.

| Quadrance | After one evaluation | After two evaluations |
| --- | --- | --- |
| $1/65$ | None | Exactly one |
| $1/2$ | Exactly one | At least two |

The [general theorem](ThermalBlankReturn.lean) uses the positive entry and two local return equalities of [polar_select](../polarization/RHPolarSelection.lean#L46). It supplies both tables at each admissible unit. The [closed example](ThermalBlankModel.lean) realizes the change in multiplicity on one solution. The fractions in the table follow by substitution into the first two [retained peaks](RETAINED-MODES.md).

## What is counted

Let $V$ be the collection of rows retained after a positive number of evaluations from the blank. Keep a point $z$ when its compact quadrance from the origin is $q$ and some $y$ in $V$ has $L(y,z)=o$. Count distinct **rows of $z$**. Repeated names and multiple choices of $y$ give no additional rows. The [observation](ThermalBlankShell.lean) mentions only these readings and agreement of rows. It uses the full partner table. Restricting the test to two points in the open ball would exclude every blank.

Write $d$ for the positive scalar at the retained peak, $m=d^2$ for its squared radius and $u=1/d$. The [nearest contact](ThermalRetainedContact.lean) has squared radius $p=1/m$. Its compact quadrance is

$$
t=\frac{p}{1+p}=\frac{1}{1+m}.
$$

The [classification](ThermalBlankClass.lean) applies to every realized shell. Every nonnegative quadrance with positive complementary spread has such a shell.

| Number of distinct rows | Exact condition | Reason |
| --- | --- | --- |
| None | $q<t$ | A blank would contradict the least contact radius. |
| One | $q=t$ | The nearest contact is unique up to row agreement. |
| At least two | $q>t$ | Opposite perpendicular offsets keep the same contact. |

For the last row, write the larger squared radius as $p+b^2$ with $b$ nonzero and self-adjoint. The recovered plane [supplies the points](ThermalContactSplit.lean) $(u,b)$ and $(u,-b)$. Both have unit pairing with $(d,0)$. Their second coordinates distinguish their rows. This proves a lower limit of two without claiming that the shell contains exactly two.

The [single blank criterion](ThermalBlankStage.lean) holds for *all* candidates $q$. An observed blank itself supplies the required shell. After [any positive continuation](ThermalBlankLater.lean), the previous single blank splits and the new single blank occurs where there had been none. This rules out a stationary or periodic sequence of these readings under repeated retention. Choosing to repeat retention is still a choice of observation. Physical time, an obligatory expansion and a reset have not been derived.

## Two readings of the same criterion

For a candidate $Y$, double it and read the result as quadrance or as complementary spread. The [two identifications](ThermalBlankRatios.lean) are

$$
\begin{aligned}
\text{one blank at }2Y &\iff Y=S=\frac{1}{2(1+m)},\\
\text{one blank at }1-2Y &\iff Y=T=\frac{m}{2(1+m)}.
\end{aligned}
$$

Thus the same observation recovers both greatest fitting ratios from [contact cooling](CONTACT-COOLING.md). The two ratios agree precisely at $m=1$. The proof of the multiplicities is independent of the mode fit. Assigning a physical temperature to either ratio requires an interpretation.

## What the blanks say about a shell total

Consider a positive recovered count ratio $Y=d'/c$ with $2d'<c$. The [addition test](ThermalBlankCut.lean) forms $U=T+Y$. With $a=2(1+m)$ one representative is $U=(cm+ad')/(ac)$. The identity

$$
2U=1-t+2Y
$$

makes the earlier [shell total cutoff](TOTAL-CUTOFF.md) visible in the count at $q=2Y$.

| Blanks at $2Y$ | Doubled sum | Consequence for the combined counts |
| --- | --- | --- |
| None | $2U<1$ | A finite shell total exists. |
| One | $2U=1$ | No least upper value exists. |
| At least two | $2U>1$ | Every positive bound is exceeded in every covering report satisfying the window test. |

The addition of $Y$ is the question being tested. The result identifies its threshold and does not require a physical process to perform that addition. At equality the theorem excludes a least upper value. The strict upper case gives the stronger conclusion about every proposed bound.
