# Which returning collection can energy measurements distinguish?

Fix a solution of the [original datum](../polarization/RHPolarSelection.lean#L46) at any recovered unit. A collection returns if some positive finite number of [paired evaluations](FINITE-RETURNS.md) gives the same members. Every such collection is already fixed after one evaluation.

Measure the weighted energy $E$ of a compact diagonal and its contact. For a positive scalar $a$, ask whether **some input in the collection** gives

$$
a(E-\tfrac12)<1.
$$

Call this resolving the gain $a$. Larger gains demand finer precision. The [selection theorem](ThermalReturnSelection.lean#L26) proves that the answers determine all memberships among returning collections. Exactly one returning collection resolves every positive scalar gain. It contains every other returning collection.

The unit also generates a least nonempty returning collection. Whether it is the largest one is the same question as whether recovered counts exceed every positive scalar. That question remains open.

## A local reading without a largest shell

For a row $x$ of squared radius $b$, evaluate its compact diagonal $d$. Take a nearest contact of that single row and read both sets of modes. The [definition of the energy](ThermalReturnReading.lean) uses these modes and [spread weighting](SPREAD-BALANCE.md). It asks for no peak of a whole collection, no count grid and no energy balance. Every input has a reading.

The [local calculation](ThermalReturnLocal.lean#L28) works at arbitrary scalar squared radii. Write $m$ for the squared radius of $d$, $p$ for that of its contact, and $T,S$ for the outer and contact temperatures. The geometry gives $m=(1+b)^6\ge 1$, $mp=1$ and

$$
0<2S\le 2T<1,\qquad 2T+2S=1.
$$

The contact gives a blank partner reading at $d$. The measured raw energies weighted by $2S$ and $2T$ obey the same conservation equation $2E+G=4$ as at the finite observations, where $G$ is the product of the second form diagonals. Put $F=2+m+p$, $L=3F+4$ and $P=(2T)(2S)$. Then

$$
E>\tfrac12,\qquad L(E-\tfrac12)=6,\qquad
(3+4P)(E-\tfrac12)=6P.
$$

At the blank input $m=p=1$, $T=S=1/4$ and $E=7/8$. Every positive passage gives [another reading](ThermalReturnMove.lean#L28) in the output collection with larger $m$, smaller $p$, higher $T$, lower $S$ and strictly smaller $E$. The output diagonal has squared radius $n\ge m+1$. Hence $m+p\le m+1\le n<n+1/n$, so $L$ increases and the excess falls. This is an existence statement for each input. It does not order every pair of readings in successive collections.

## How one test recovers the range of radii

The [test](ThermalReturnTest.lean#L90) on any returning collection $R$ has three equivalent forms for each positive $a$.

1. Some reading resolves $a$.
2. Some member of $R$ has squared radius greater than $a$.
3. One reading resolves $a$ and its direct cold entropy interval $[\ell,u]$ satisfies $0<S<p<\ell\le u$ and $au<1$.

For the forward implication, $6a<L$. Closure under paired evaluation puts the diagonal in the collection. The [scale calculation](ThermalReturnScale.lean) uses closure of the range of radii under multiplication and its inclusion of every count to produce an actual squared radius above $L$.

Conversely, the range containing $a$ also contains $6a$. Use an input of squared radius above $6a$. Its diagonal gives $6a<m<L$, so the energy test succeeds. The [cold entropy calculation](ThermalColdScale.lean) gives $u<4p=4/m$ at the very same observation. This proves the joint test. The original energy witness need not resolve both tests. For instance at $m=1$ the excess is $3/8$ and the direct cold upper endpoint is $3$.

## What is determined

For returning collections $R,V$, the [order theorem](ThermalReturnOrder.lean#L44) gives

$$
R\subseteq V\quad\Longleftrightarrow\quad
\text{every positive gain resolved in }R\text{ is resolved in }V.
$$

Each radius in $R$ is surpassed by a positive one in $R$. Apply the test there and use the [comparison of returning collections](FINITE-RETURNS.md) to recover membership. The empty collection is allowed. No decision procedure for comparing arbitrary collections is assumed.

The [greatest collection](ThermalReturnGreatest.lean#L25) gathers every row belonging to some collection that reproduces all its members. It returns and has radii above every positive scalar. Thus it resolves every positive gain. The order theorem then proves uniqueness among collections doing so. The [closed example](ThermalReturnModel.lean#L24) exhibits such a collection, two distinct readings and no nearest contact for the collection as a whole.

The [least nonempty collection](ThermalReturnFinite.lean#L27) is formed by all rows reached from the unit. It resolves $a$ precisely when some recovered count exceeds $a$, equivalently when a [positive retained observation](ENERGY-ENDPOINT.md) resolves $a$. This uses an actual diagonal in an earlier collection for that observation. There is no predecessor premise.

Finally, a returning collection has arbitrarily improved readings relative to each of its own readings. It has no largest squared radius, no global nearest contact and no least measured excess. All its finite positive paired continuations have the same members and [cannot reset to the unit alone](ThermalReturnGreatest.lean#L52). A fixed set of readings can contain strict comparisons. That fact alone gives no prescription for which reading must occur next in physical time.
