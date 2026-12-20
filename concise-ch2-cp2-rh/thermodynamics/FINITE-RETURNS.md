# Finite returns, uniqueness and contact energy

For [paired evaluation](PAIRED-RETURN.md), **a collection that returns after any positive finite number of evaluations is already fixed after one**. The result holds for arbitrary starting collections, including infinite collections with no largest radius. It uses no temperature or count cofinality hypothesis.

There is also a link between two questions that appear quite different. **Uniqueness of the nonempty fixed collection is equivalent to the measured contact energy eventually falling below every positive scalar tolerance.** These implications run both ways. The equivalence leaves open whether either property holds for every solution of the datum.

[Weighted energy tests](RETURN-PRECISION.md) also recover the inclusion relation among all returning collections. One collection resolves every positive scalar gain and is the greatest by inclusion. The question above asks whether the rows generated from the unit already exhaust it.

The [public theorem](ThermalPeriodReturn.lean#L26) uses the input of [kernel selection](../polarization/RHPolarSelection.lean#L46) verbatim. The [closed example](ThermalPeriodModel.lean#L23) exhibits a nonempty fixed collection and an actual positive contact energy on the same solution.

## What returns?

Let $Q$ be the original relation. Work at any recovered unit. Let $P$ act on a collection $U$ of rows by taking all compact cells on $U$ and all partner cells on the open spheres whose diagonals match compact diagonals in $U$. This [definition](ThermalRemoveEmpty.lean#L23) has no clause retaining old members or inserting a blank. A [passage](ThermalPairPass.lean#L24) consists of one or more paired evaluations, allowing agreement on membership between steps. A return means that the final collection has exactly the same members as the initial one.

The underlying solution of $Q$ stays fixed throughout. The question concerns collections of readings of its two tables. Nothing in this calculation prescribes the advance of physical time. In particular the four-step symmetry of the point geometry and a four-step cycle of distinct collections are different statements.

## How a returning collection reproduces every emitted row

Write $r$ for the squared radius of an input. Its compact diagonal has squared radius $(1+r)^6$. Thus [each input is surpassed](ThermalPassGrowth.lean#L24) after every positive passage. This does not say that the entire earlier collection is included.

Suppose $U$ returns. Every row in $U$ is an output of an earlier evaluation, hence a scalar cube. Say a nonnegative scalar is [within the radii](ThermalInsideRadii.lean#L22) of $U$ if an actual squared radius of $U$ exceeds it. For nonempty $U$ this range contains every [recovered count](ThermalInsideRadii.lean#L47) and is closed under [products](ThermalInsideProduct.lean). Diagonal growth along the return proves both assertions. No step requires the counts to exceed all scalars.

**Partner cells.** A larger compact radius supplies a larger matched sphere. The [Gram comparison and contact construction](ThermalPartnerTransport.lean#L24) reproduce the original pairing on this one sphere, including the perpendicular case. Thus partner outputs persist even along a passage that never returns.

**Compact cells.** Write $N(a)=aa^*$ and $\tau(a)=a+a^*$. A compact output has the form $(1+z)^3$ with $z=xy^*$, for two scalar cubes $x,y$. In particular $z$ is a cube. The [sixth-root construction](ThermalTurnRoot.lean#L37) gives
$$
u^6=z,\qquad \tau(u)\geq 0,\qquad \tau(u)^2\geq 2N(u).
$$
The last inequality comes from the nonnegative trace of $u^2$. Of three cube roots of $z$ summing to zero, one has nonnegative trace. Taking a square root and choosing its sign supplies $u$. These choices witness membership in a collection that reads **all** cells.

For a candidate $a$ with trace $1+g$ and $g>0$, put $p=1-1/a$. The [partner reading](ThermalTraceOutput.lean#L25) at pairing $p$ is $a^3$, and
$$
N(a)N(p)+g=N(a).
$$
If an input radius $R$ satisfies $Rg>2N(a)$, the matched sphere of squared radius $R/(1+R)$ realizes the pairing. A [sufficient condition](ThermalInsideEmit.lean#L24) for such a sphere is that $N(a)$ lies within the radii of the returning collection and some recovered count $B$ has $Bg\geq1$. The product property then supplies a radius exceeding $2BN(a)$.

Set $n=N(u)$. The two cases of the [compact calculation](ThermalCompactAgain.lean#L27) cover all inputs.

* If $2n^2\leq1$, then $8N(z)\leq1$. Take $a=1+z$. The [two norm identities](ThermalTurnSmall.lean#L23) give $N(a)\leq4$ and $4(\tau(a)-1)\geq1$. The partner face therefore emits the answer, which persists through another evaluation.
* If $2n^2\geq1$, then $\tau(u)^4\geq2$. Factoring $\tau(u)^4-1$ supplies a [count](ThermalTurnLarge.lean#L99) amplifying $\tau(u)-1$ to at least one. Also $n^6=N(z)\leq N(x)N(y)$, so [the root fits](ThermalInsideRoot.lean#L24). The partner face emits both $u^3$ and $(u^*)^3$. Their compact reading is $(1+u^6)^3=(1+z)^3$.

The constants in these witnesses do not select a physical scale or restrict the allowed inputs. The construction proves the exact inclusion $P(U)\subseteq P^2(U)$. An [arithmetic test](test_thermal.py#L1562) checks both cases on rational complex samples.

**Closing the cycle.** Monotonicity carries this inclusion around the return. It first gives $U\subseteq P(U)$, then $P(U)\subseteq U$. Hence [every finite return is fixed](ThermalPassPeriod.lean#L40). All subsequent collections agree with it. A shell with one blank cannot be in such a collection, since [every later evaluation splits the blank](ThermalPassGrowth.lean#L47).

## What would force uniqueness?

For any two returning collections $U,V$, the [same construction](ThermalPassPeriod.lean#L63) proves
$$
U\subseteq V
\quad\Longleftrightarrow\quad
\text{each squared radius in }U\text{ is exceeded by one in }V.
$$

Let $H$ be the least nonempty fixed collection, the union reached from the unit by paired evaluation. There is also a [greatest fixed collection](ThermalPassGreatest.lean#L25), $G$. Take the union of all collections $B$ satisfying $B\subseteq P(B)$. Monotonicity gives $G\subseteq P(G)$ and hence $P(G)\subseteq P^2(G)$. Thus $P(G)$ is itself included in the union. The [cubes of scalars at least one](ThermalLargeSupply.lean) supply such a $B$ with squared radii above every nonnegative scalar. This tests uniqueness even on carriers where the recovered counts might leave some radii uncovered.

Every nonempty fixed collection contains $H$ and lies within $G$. They all coincide exactly when $H$ has radii above every positive scalar. The [comparison with counts](ThermalRetentionGrowth.lean#L63) then gives the [uniqueness criterion](ThermalPassGreatest.lean#L46).

A different test asks what would survive **any history with predecessors**. Consider all families in which every member has a predecessor in the family under $P$. Every nonempty member contains $H$. Indeed the rows common to the nonempty members include the unit and are closed under $P$. Conversely the family consisting of $H$ alone has predecessors. Consequently [exactly the rows of $H$](ThermalPassPast.lean#L26) are mandatory in every such history. This quantifies over proposed histories without requiring that every solution have a past.

## The same criterion through cooling

Start with the blank and retain earlier rows after each evaluation. At a positive recovered count $i$ in [this sequence](ThermalObservation.lean#L25), [read](ThermalContactEnergyAt.lean#L23) the contact energy $C_i$ from the fitted ratio and the two form diagonals. Existence and agreement up to row names are proved. For the measured peak $m$ and contact squared radius $p$, the [observed identities](ThermalEnergyStage.lean#L23) give
$$
i\leq m,\qquad mp=1,\qquad 0<C_i<p<2C_i .
$$

For each positive scalar gain $g$ the [three tests](ThermalEnergyGain.lean#L23) are equivalent.

1. Some recovered count exceeds $g$.
2. At some positive stage $gC_i<1$.
3. At every sufficiently late stage $gC_i<1$.

For example, a single success gives $g<2m$ and $2m$ is a recovered count. In the other direction a count exceeding $g$ works at every stage from that count onward. The [tests at one shell](ThermalGainsReturn.lean#L26) say that cold suppression at quadrance $q$ is equivalent to $C_i<q$ at some stage, and to that inequality at every sufficiently late stage. It is also equivalent to a [split on that shell in every nonempty returning collection](ThermalPassPast.lean#L65).

Putting these results together gives the equivalences
$$
\begin{aligned}
H=G
&\iff \text{there is a unique nonempty fixed collection}\\
&\iff \text{recovered counts exceed every positive scalar}\\
&\iff \text{contact energy eventually falls below every positive scalar tolerance}\\
&\iff \text{every nonblank point is cold-suppressed}.
\end{aligned}
$$

At all recovered count precisions, cooling already follows unconditionally. The equivalences isolate the extra question about **arbitrary scalar** precision. They neither assume that property nor assert that it fails. The [closed example](ThermalGainsModel.lean) gives opposite suppression results at the origin and the unit.

There is no finite stage with zero contact energy. The fixed collection $H$ cannot return to the single unit by this evaluation. Any proposed physical cycle would therefore have to explain how it differs from a finite cycle of these collections. No reset rule is inserted.
