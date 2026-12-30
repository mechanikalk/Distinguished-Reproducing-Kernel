# Recovering temperature from energy and entropy

The earlier thermodynamics paper asks whether $dU=T\,dH$ along a family of equilibria with fixed external data. Its $H$ is the raw entropy. The [zero-temperature question](THERMODYNAMIC-LAWS.md#third-law) concerns a different, normalized entropy. Neither question asks whether the two energies of a paired observation add up to a constant.

The [tangent theorem](ThermalTangentReturn.lean#L26) starts from [the original three clauses](../polarization/RHPolarSelection.lean#L46). It characterizes $T$ as the **unique supporting slope** for the energy changes measured against the raw entropy intervals. It also describes exactly how the intervals of possible secant slopes close in on that value. These are order statements on the recovered rows. They require no choice of real completion or assumption that a scalar logarithm realizes all entropy tests.

## What is measured?

One observation has squared radii $p,q$, sum $A=p+q$ and product $G=pq$. Let $i,j,B,H$ play the same roles at a cooler observation. Here $H=ij$ denotes the cooler radius product. The two forms in the warmer observation have diagonals $1+p$ and $1+q$. Its energy is $U=T(2+A)$. The [measured identity](ThermalCoupledEnergy.lean#L23) gives $4U=2A+q$. Read the other energy $V$ in the same way.

[RawChord](ThermalRawChord.lean#L25) uses the radii alone. It compares the energy change $J$ and a raw entropy interval $[l,u]$ by the following relations.

$$
4J+(2B+j)=2A+q,\qquad B+d=A,\qquad YH=G,\qquad
[l,u]\in\mathcal E(d,Y).
$$

Here $\mathcal E$ means [translate an interval for the factor by the displacement](ThermalPrecision.lean#L44). A scalar log would give the expression $d+\log Y$. The test contains no temperature or candidate slope.

For positive count ratios, the independently measured [shell total](ThermalPartitionSample.lean#L25) $Z$ satisfies $6Z=G$. Hence $Y$ is exactly the quotient of the two shell totals. For general scalar ratios, the theorem uses the actual radius products. The identification with the emitted total has only been made where the count construction applies.

## What happens between two observations?

For every pair at $0<S<T$, [the direct measurement](ThermalChordRead.lean#L38) gives a positive change $J=U-V$ and positive endpoints with

$$
T l=J=S u .
$$

[Every other report](ThermalRawChord.lean#L50) for the same observations gives the same energy change, with lower endpoint at most $u$ and upper endpoint at least $l$. This includes arbitrary subdivisions, outward weakening of intervals and changes of representatives.

For example, at $S=1/4$ and $T=1/3$ the direct interval is $[87/40,29/10]$ and $J=29/40$. Multiplying the smaller endpoint by $1/3$ and the larger endpoint by $1/4$ gives the same answer.

[The exact secant statement](ThermalChordSecant.lean#L44) is

$$
\{v:\exists z\in[l,u],\ vz=J\}=[S,T].
$$

The proof constructs a quotient at every $z$ and realizes every value in the displayed range. These are possibilities from the direct interval. Further subdivisions may narrow the set. Any value passing every test has to pass this one.

## Which slope survives both directions?

Fix the pair of radii at one observation. The [support test](ThermalEntropyTangent.lean#L27) compares a trial $v$ with the reports at all positive observations whose first squared radii are smaller or larger.

| Direction | Required comparison for every raw report |
| --- | --- |
| From a smaller first radius into the fixed pair | $J\le v u$ |
| From the fixed pair to a larger first radius | $v l\le J$ |

The two inequalities express the support condition using the available intervals. They allow uncertainty in each entropy change. The [ordering of first radii](ThermalModeMaximum.lean#L30) agrees with the ordering of fitted ratios. [Overlap with the direct readings](ThermalTangentSupport.lean#L25) makes $T$ pass every test. A single incoming measurement [forces any passing trial to be positive](ThermalTangentSupport.lean#L51).

The [range theorem](ThermalRatioRange.lean#L21) realizes a positive ratio by two measured shells exactly when $2T<1$. [Bisecting scalar gaps](ThermalRatioRange.lean#L47) gives observations on both sides of every interior ratio, as close as any strict scalar comparison requires. This uses the first spread to handle the upper boundary and does not assume that counts exceed all scalars.

The [uniqueness proof](ThermalTangentSelect.lean#L25) now gives a counterexample to every wrong positive trial.

- If $v<T$, take an actual observation with $v<S<T$. The direct incoming report gives $J=S u>v u$.
- If $v>T$, take an actual observation with $T<R<v$. The direct outgoing report gives $J=R l<v l$.

Thus the only supporting slope is $T$ up to row agreement. For any open interval around $T$, every positive pair of temperatures lying in that interval has its entire direct secant range inside it. Pairs can approach from both sides. This is the internal interval form of the equilibrium first law. A derivative of an external scalar entropy function or an energy conservation law for an isolated physical system would require separate identifications.

The [closed witness](ThermalTangentModel.lean#L23) realizes a shell total at $1/3$, the unique tangent there and incoming and outgoing measurements on the same tables. [Exact rational tests](test_thermal.py#L2049) include trials close to both boundaries and alternative subdivisions.
