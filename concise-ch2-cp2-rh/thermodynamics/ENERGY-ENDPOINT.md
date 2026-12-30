# Can a retained observation freeze?

At every positive finite stage the weighted energy $E$ lies strictly above $1/2$. Its excess $x=E-1/2$ is positive and can be reduced by any positive count factor by passing to a sufficiently late stage. The same measurements link the excess to the two temperatures, a product of measured shell totals and finite counts.

The [main theorem](ThermalExcessReturn.lean#L28) starts with [the three original clauses](../polarization/RHPolarSelection.lean#L46). Every statement below holds at every recovered unit. Equalities are agreements of comparison rows. A stage is an index in the [retained construction](RETAINED-MODES.md). Compulsory passage of physical time remains open.

## Four readings of the same excess

Let $m$ be the peak squared radius and $p$ the nearest contact squared radius. Write $T,S$ for the two fitted temperatures, $t=2T$, $u=2S$. Then $mp=1$, $t+u=1$ and $um=t$. The [energy reading](ThermalExcessReading.lean#L24) weights the outer energy by $u$ and the contact energy by $t$, the first spread on each side. The [spread comparison](SPREAD-BALANCE.md) explains why the projection counts select these weights. The question about this particular energy is ours. No heat flow, closed physical system, energy threshold or new input to the datum is assumed.

The [joint measurement](ThermalExcessAt.lean#L28) gives the following identities at the same observation.

| Independent reading | Equation |
| --- | --- |
| Product $Z$ of the two shell totals at common outputs | $x=54Z$ |
| First form product $F=(1+m)(1+p)$ | $(3F+4)x=6$ |
| Product $P=tu$ of the two first quadrances | $(3+4P)x=6P$ |
| Counts $D,J$ within the four spreads and the paired differences of quadrances | $D(2E)=D+108J$ |

Here $D$ names a count, distinct from the outer energy denoted by $D$ in the spread comparison. Each equation fixes the value up to row agreement.

### Why can the readings be combined?

One [weighted reading](ThermalExcessReading.lean#L43) obeys $2E+G=4$, where $G$ is the product of the two second forms. The [two observed radii](ThermalExcessCore.lean#L29) attain the largest fitting temperatures by [the mode maximum theorem](ThermalModeMaximum.lean). At these very fits the [emitted products](SHELL-TOTALS.md) have a least upper value $Z>0$, an actual sample strictly below $Z$, and satisfy

$$
G+108Z=3,\qquad (3F+4)(9Z)=1 .
$$

[Cancel the common $G$](ThermalExcessIdentity.lean#L21) to obtain $2E=1+108Z$. Multiplying the second identity by six then gives $(3F+4)x=6$. The [temperature proof](ThermalExcessTemperature.lean#L21) uses the two inverse first spreads to obtain $FP=1$. Multiplying the last equation by $P$ gives the third reading.

The [finite report comparison](ThermalExcessGrid.lean#L27) constructs a projection step reaching both contact quadrances. Every step reaching them yields [two positive counts](COUNTED-PRODUCTS.md) with $DZ=J$. For every choice of their representatives the [test on an arbitrary trial row](ThermalExcessCount.lean#L18) gives

$$
D(2W)=D+108J \quad\Longleftrightarrow\quad W=E .
$$

There is no temperature, energy or emission in the definition of a window count. The equation with the measured $E$ follows from counting and the common product identity.

At $m=1$, $P=1/4$, $D=144$, $J=1$ on the coarsest grid. Both tests give $x=3/8$, hence $E=7/8$. At $m=64$ they give $x=384/12931$, hence $E=13699/25862$. Refining either grid changes the counts while leaving the answer unchanged.

## The two formal endpoints

Set $x=0$ in the temperature equation and keep $t+u=1$. The [endpoint test](ThermalExcessEndpoint.lean#L18) gives exactly

$$
(t,u)=(1,0)\quad\text{or}\quad(t,u)=(0,1).
$$

Indeed the product must vanish, and the sum fixes the other entry. Conversely both pairs solve the equation. In temperature units these are $(1/2,0)$ and $(0,1/2)$. The polynomial alone leaves the orientation open.

There is another constraint. The peak $m$ is a positive count, hence $m\ge 1$. Since $um=t$, [every measured pair](ThermalExcessOrientation.lean#L26) has $0<u\le t<1$. Keeping the weak comparison $u\le t$ [together with the zero-gap equation](ThermalExcessOrientation.lean#L50) leaves just **$(T,S)=(1/2,0)$**. The strict inequalities exclude that pair from every positive finite observation. The [zero measurement](THERMODYNAMIC-LAWS.md#third-law) at the origin does not supply its missing partner at $1/2$.

## Can the excess stop falling above zero?

Put $L=3F+4$. For every positive gain $a$ the [exact precision test](ThermalExcessGain.lean#L23) gives

$$
ax<1 \quad\Longleftrightarrow\quad 6a<L .
$$

The [count comparison](ThermalExcessRange.lean#L19) uses $mF=(1+m)^2$ and $m\ge 1$. At observation $i$ it gives an actual count $h$ with

$$
i\le m<L<h,\qquad h=3(1+m)^2+5 .
$$

For any positive count $a$, take $n=ah$. Every stage $j\ge n$ has a reading and its scale $L'$ satisfies $L'>j\ge ah>aL$. Comparing $L'x'=6=Lx$ gives **$ax'<x$**. This [contraction proof](ThermalExcessContract.lean#L42) uses no assumption that the counts exceed every scalar. It rules out a final positive stage in the retained construction and a positive plateau. The earlier [strict order proof](SPREAD-BALANCE.md#what-can-be-learned-from-two-stages) already excludes a return to the same weighted energy at a later positive index.

For any positive count gain $a$, at every stage from $6a$ onward the [same reading](ThermalExcessTail.lean#L26) has $ax<1$ and a direct cold entropy interval $[l,b]$ with $0<S<p<l\le b$ and $ab<1$. The stage $6a$ is sufficient. Its minimality is not asserted.

## What about arbitrary scalar precision?

The [precision theorem](ThermalExcessPrecision.lean#L49) proves equivalence of the following statements.

1. For each positive scalar $a$, some positive stage has $ax<1$.
2. Recovered counts exceed every positive scalar.
3. For each positive scalar $a$, some cold reading admits an entropy interval whose upper endpoint $b$ satisfies $ab<1$.
4. For each such gain, every reading at all sufficiently late stages simultaneously resolves the energy excess and a direct cold entropy interval.

A single witness of $ax<1$ yields $a<6a<L<h$ and thus a larger count. The converse uses a count larger than $6a$. No cofinality principle has been introduced.

There is also a [classification of positive lower bounds](ThermalExcessLower.lean#L33). A positive row $z$ bounds every excess from below exactly when $az<1$ for every positive count $a$. For the forward implication use a reading at $6a$. In the other direction use the count $h>L$ at the observation to obtain $Lz<hz<1<6=Lx$. If $z$ passes then $2z$ passes, since $2a$ is again a count. Thus no positive lower bound can be greatest. This argument does not decide whether a positive lower bound exists. Excluding one by a contradiction alone would also leave the constructive task of exhibiting a count at each requested scalar precision.

The [closed example](ThermalExcessModel.lean#L24) exhibits both counts, the unique trial energy at the first positive observation and a later observation with less than half the initial excess. [Rational checks](test_thermal.py#L2166) include the exact threshold and both zero-gap solutions. A physical interpretation of the readings, compulsory evolution and a transition from a limiting state back to the first one remain open.

The [local energy test](RETURN-PRECISION.md) extends the gap equation to arbitrary compact diagonals. It distinguishes returning collections even when there is no greatest radius. The existence of a collection resolving every positive gain follows independently of count cofinality.
