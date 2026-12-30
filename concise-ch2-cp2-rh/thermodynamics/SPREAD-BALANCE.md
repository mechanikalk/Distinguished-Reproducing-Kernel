# A conserved combination of paired measurements

At every positive retained observation take the outer and contact energies $D,C$ and the product $G$ of the two **second** form diagonals. The raw sum $D+C$ [increases](MEASURED-ENERGY.md#the-two-changes-in-one-observation). What if we first read each energy with the spread of its own first shell?

The [paired theorem](ThermalSpreadReturn.lean#L27) gives the same answer at every recovered unit. Write $u,v$ for those two spreads. Then

$$
E=uD+vC,\qquad \boxed{2E+G=4}.
$$

Between any two ordered positive observations $E$ falls and $G$ rises by twice the loss. Once the coefficient of the independently measured product $G$ is one, the relative coefficient and the constant above are the only ones that work. The theorem selects this relation in the specified class of linear combinations. The physical interpretation of its terms remains open.

## How are the weights fixed?

The [report](ThermalSpreadReport.lean#L24) records the observation, the mode pairs, their energies and the second product. No weights enter it. Let $m,p$ be the first squared radii, with $mp=1$. The [two measured ratios](ThermalCoupledComplement.lean#L24) give

$$
u=\frac1{1+m}=2S,\qquad v=\frac1{1+p}=2T,\qquad
u+v=1,\qquad um=v,\qquad vp=u.
$$

In particular the spreads return the same unit on the constant reading and on the two radii. Ask which trial rows $a,b$ have both properties.

$$
a+b=1,\qquad am+bp=1 .
$$

Subtracting the two relations for the spreads gives $(a-u)(m-p)=0$. [The full comparison](ThermalSpreadTrial.lean#L26) tests arbitrary rows. When the radii differ it forces $a=u,b=v$. At $m=p=1$ every scalar pair with unit sum works. The two energies then agree, so [every passing pair gives the same energy](ThermalSpreadFixed.lean#L45) even in that case. This test does not demand that trial weights be positive.

A second measurement separates the weights even at that first observation. On the outer shell let $h$ be the count of single projection reports and $R$ the count of ordered pairs. The [projection census](ThermalProjectionCensus.lean#L23) gives $h=1+m$ and $R=h^2$. The [comparison with the spreads](ThermalSpreadCensus.lean#L25) yields

$$
u R=h,\qquad v R=R-h=mh .
$$

Among all trials with $a+b=1$, the count test $aR=h$ is equivalent to the two weights being $u,v$. The census enters independently of the energy calculation. Giving each energy its first spread is the comparison studied here. Requiring these tests of an arbitrary physical measure would need further justification.

## Why does the sum stay fixed?

Let $x,y$ be the first forms at the two observations of the same pair, and $w,z$ the second forms. Thus $G=wz$, $D=T(x+w)$ and $C=S(y+z)$. Put $F=xy$. The [two channel equations](ThermalPairChannels.lean#L24) give

$$
x+y=F,\quad uvF=1,\qquad 3(w+z)=4G,\quad
(3+4uv)G=9.
$$

The last two give $uv(w+z)+G=3$. [Reading each energy with the corresponding spread](ThermalSpreadForms.lean#L42) gives $2uD=uv(x+w)$ and $2vC=uv(y+z)$. Consequently

$$
2E=uv(x+y)+uv(w+z)=1+(3-G).
$$

[This part of the proof](ThermalSpreadBalance.lean#L23) uses the two measured mode pairs and reciprocal first radii. No stage comparison, projection count, evolution law, or heat transfer is needed.

## How close is the energy to its lower endpoint?

At the same peak and contact, let $Z$ be the [product of the two measured shell totals](SHELL-TOTALS.md#what-fixes-the-conversion). The [shell identities](ThermalMassIdentity.lean#L26) give $G+108Z=3$ and $9(3F+4)Z=1$. Eliminating the common product $G$ yields

$$
E-\frac12=54Z=\frac{6}{3F+4},\qquad F=m+2+\frac1m.
$$

Thus the excess above one half is exactly proportional to the least upper value measured on common diagonal outputs. At every positive finite stage the excess is strictly positive and smaller than $2/m$. It gives no rule requiring a restart.

The excess can also be read by counting. Write $B$ for the number of ordered reports within the four spreads and $J$ for the number within the paired differences of quadrances. The [finite count comparison](COUNTED-PRODUCTS.md#what-identifies-the-products) gives $BZ=J$. Hence $B(2E-1)=108J$. Both counts scale by the same factor when the step is refined. For example, the first observation has $B=144,J=1$, giving $E=7/8$. The [energy endpoint theorem](ENERGY-ENDPOINT.md) derives both identities in Lean and proves that the two counts select exactly this energy at every fitting resolution. The [rational checks](test_thermal.py#L2089) also check the estimate $E-1/2<2/m$.

## What can be learned from two stages?

[The order comparison](ThermalSpreadOrder.lean#L25) independently proves $G'>G$ and $D'+C'>D+C$ for any two positive stages with increasing counts. Combining the two balances gives $2(E-E')=G'-G>0$. Suppose a competing coefficient $t$ and constant $z$ work at both stages. Subtraction gives

$$
t(E-E')=G'-G=2(E-E').
$$

The difference is nonzero, so [the only possible pair](ThermalSpreadTransfer.lean#L24) is $(t,z)=(2,4)$. [The two-stage theorem](ThermalSpreadChange.lean#L26) allows separate trial weights at each end. Every pair passing both unit tests gives the same $E$ at that end.

| First squared radius $m$ | Spreads $(u,v)$ | $E$ | $G$ | $2E+G$ |
| ---: | ---: | ---: | ---: | ---: |
| $1$ | $(1/2,1/2)$ | $7/8$ | $9/4$ | $4$ |
| $64$ | $(1/65,64/65)$ | $13699/25862$ | $38025/12931$ | $4$ |

The [closed example](ThermalSpreadModel.lean#L24) exhibits the first two stages. [Rational checks](test_thermal.py#L2089) include interchanged weights, equal radii, large counts and near misses for the coefficient. The rise of the unweighted energy and the fall of the weighted one are compatible. It remains to determine which physical process, if any, is described by the conserved combination.
