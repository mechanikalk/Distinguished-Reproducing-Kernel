# Two norm readings of one square

**Ordinary abc is equivalent to a uniform estimate on the squares of Gaussian rows at any one recovered quarter-turn.** The [public result](AbcRightLaws.lean#L34) supplies the turn, the two readings and a construction from every original coprime sum. The uniform estimate itself is open.

[Using both original summands symmetrically](SYMMETRIC.md) also gives a primitive square. For this placement the comparison at $4k+3$ with coefficient $d^4$ descends to $k$ with coefficient $d$.

## The question and its source

[Combining three image tests](ITERATION.md#what-the-combined-answer-loses) retained only the product $abc$. The two summands still have individual rows. Which information survives if we put one summand and the height on perpendicular axes and square the resulting row?

Choosing this comparison is a research decision. Its ingredients are already present in the selected solution. A [turn](../RHLattice.lean#L17) $I$ with $I^2=-1$ [exists](../RHLattice.lean#L25). A [Gaussian row](../RHLattice.lean#L21) has signed count coordinates. Its [norm](../RHNorm.lean#L18) is its product with its reflection. The norm of a product [multiplies](../RHNorm.lean#L33), and the same norm [equals the sum of the coordinate squares](../RHNorm.lean#L107). Both equations apply to one output. All equalities below mean agreement of rows.

Fix any such $I$. The [observation](AbcTurnMeasure.lean#L21) starts with a Gaussian row $G$ and observes

$$H=G^2=x+Iy$$

where $x,y$ are positive coprime counts. Positivity and coprimality specify the domain to be tested. The definition makes no demand about norms, radicals, heights or a right triangle. The construction below proves that this domain suffices to test **every** original coprime sum.

## What the readings force

[Read](AbcTurnMeasure.lean#L28) $z=N(G)$, $K=N(H)$, $g=xyz$ and $s=\operatorname{rad}(g)$. The [existence proof](AbcTurnMeasure.lean#L68) compares multiplication and the coordinate formula on $H$ to obtain

$$K=z^2=x^2+y^2.$$

The [four output rows are unique](AbcTurnMeasure.lean#L32) for the same observation. Coprimality [passes to the squares](AbcLegs.lean#L21). The [radical of the product of the three squares](AbcTurnMeasure.lean#L57) is $s$, since a prime image contains $g^2$ exactly when it contains $g$. This produces a coprime sum with the same height and radical as the norm reading.

The primitive sum also gives [one root of minus one modulo the full norm](AbcNormRoot.lean#L18). Since $y$ is coprime to $K$, choose $t$ with $yt\equiv1\pmod K$. Then $u=xt$ satisfies $K\mid u^2+1$, so the same $u$ works at every divisor of $K$. If $z$ were even, $4$ would divide $K$, but a square plus one has remainder one or two modulo four. Thus [$z$ is odd](AbcNormRoot.lean#L42). By the [prime root criterion](../number-theory/CountClass.lean#L115), [every prime divisor of $z$ is one modulo four](AbcNormRoot.lean#L69).

At each positive count $p$ the [question on Gaussian squares](AbcTurnBound.lean#L28) asks for a common positive count $H_p$ such that

$$K^p\le H_p s^{p+1}.$$

The multiplier must work for all observations at the fixed turn, including every choice of representatives. [Ordinary abc implies the same estimate for primitive sums $x^2+y^2=z^2$](AbcTurnBound.lean#L41) by restriction. [That estimate gives the Gaussian one](AbcTurnBound.lean#L46) at the same exponent with the same multiplier.

## Constructing an observation for every original sum

Take $a+b=c$ with positive coprime counts and write $n=abc$, $r=\operatorname{rad}(n)$. [At least one summand is odd](AbcOddLeg.lean#L24). Choose its name to be $b$. The proof handles both orders.

For every turn, [square the same input](AbcTurnSquare.lean#L24),

$$G=c+Ia,\qquad G^2=x+Iy,\qquad
 x=b(a+c),\quad y=2ac,\quad z=c^2+a^2.$$

The [difference of squares](AbcSquareJoin.lean#L30) gives $x=c^2-a^2$. In particular $x+2a^2=z$ and $x+z=2c^2$. Applying [the difference identity again](AbcSquareJoin.lean#L39) gives $z^2-x^2=(2a^2)(2c^2)=y^2$. The Gaussian calculation constructs the actual input and output rows and gives their two norms. It uses the same $x,y,z$ as the count calculation.

[The legs are coprime](AbcOddLeg.lean#L34). The original sum makes $a,b,c$ pairwise coprime. The extra factor $a+c$ is coprime to both $a$ and $c$. Neither $b$ nor $a+c=b+2a$ is even. Hence no prime dividing $2ac$ divides $b(a+c)$. [The construction](AbcRightLift.lean#L37) supplies the whole primitive sum and [an observation at each turn](AbcTurnBound.lean#L58).

For a fixed order the [squared coordinates, height, product and radical are unique](AbcRightLaws.lean#L18) by rows. When both summands are odd, different orders can give different outputs. As an illustration outside Lean, the coprime sums $1+5=6$ and $2+3=5$ both give product $30$. Their indicated orders give $(x,y,z)=(35,12,37)$ and $(21,20,29)$, respectively. These readings retain a distinction that the combined gap test loses.

## The exact product

Write $n=rq$ using the [constructed quotient](AbcRepeat.lean#L18). Then

$$h=2r(a+c)z,\qquad g=xyz=hq,\qquad m=x^2y^2z^2=g^2.$$

[Every prime image containing $m$ contains $h$](AbcLegSupport.lean#L18). A contribution from $a,b,c$ already occurs in $r$. The other possibilities come from $2$, $a+c$ and $z$. In the reverse direction $h$ divides $m$. The [two tests together](AbcLegProduct.lean#L19) prove the exact equality

$$s=\operatorname{rad}(m)=\operatorname{rad}(h).$$

We can separate the primes more precisely. Write $\ell=a+c$. Then $xy=2n\ell$ and [$2$ already divides $n$](AbcTwoHits.lean#L18), so [dropping the extra copy of two](AbcNewFactors.lean#L21) preserves the radical. Also [$\ell$ is coprime to $n$](AbcFreshLeg.lean#L18). It is coprime to $a$ and $c$, and a prime dividing both $\ell$ and $b$ would divide $2a$, impossible since $b$ is odd and coprime to $a$. Finally [$z$ is coprime to $n\ell$](AbcNormFresh.lean#L18) because $x^2y^2$ and $z^2$ are coprime. Thus the [exact factorization](AbcNewFactors.lean#L46) is

$$s=\operatorname{rad}(n\ell z)=r\,\operatorname{rad}(\ell)\operatorname{rad}(z).$$

In particular [$s$ divides $r\ell z$](AbcNewFactors.lean#L80), giving $s\le r(a+c)z$ without any limit on prime multiplicities.

## Why a uniform estimate here would suffice

[One descent](AbcSquareDescent.lean#L30) works as follows. Suppose a height $u^2$ and a positive base $s\le vu$ satisfy an estimate at index $2p+1$ with positive multiplier $D$. Then

$$u^{4p+2}\le D\,s^{2p+2}\le D\,v^{2p+2}u^{2p+2}.$$

Cancel the common positive power. Since $D\le D^2$, comparing squares gives $u^p\le Dv^{p+1}$. The Lean proof uses the strict reverse comparison and obtains a contradiction. It needs no square root.

Fix $p$ **before the original sum** and take $D=H_{4p+3}$ from the square estimate. [Apply the descent twice](AbcLegHeight.lean#L33).

1. With $u=z$ and $v=r(a+c)$, the estimate at $4p+3$ gives $z^{2p+1}\le D[r(a+c)]^{2p+2}$.
2. Now $c^2\le z$ and [the sum gives](AbcLegHeight.lean#L18) $r(a+c)\le (2r)c$. Descending with $u=c$ and $v=2r$ gives $c^p\le D(2r)^{p+1}$.

Thus [one common multiplier](AbcTurnUniform.lean#L21) is $C_p=2^{p+1}H_{4p+3}$. All indices, powers and this product are constructed before the proof introduces $a,b$. The two implications establish equivalence with [the primitive sum of squares question](AbcTurnUniform.lean#L52) and [the Gaussian square question](AbcTurnUniform.lean#L57). The proof needs no classification of all right triangles.

## Comparing with actual quarter-turn outputs

[One full return at each index](FULL-RETURN.md) suffices if it realizes every selected height dividing some return. Indeed the root of minus one modulo the primitive norm $K$ makes this a test that some return passes. It even suffices to capture its root $z$ at the common output. The [resulting estimate](AbcReturnSquare.lean#L61) gives a coefficient for this family and the preceding descent then applies.

## The missing estimate

The identities constrain the norm and the contributing prime images. They leave open how large $K^p$ can be relative to $s^{p+1}$ across *all* primitive observations at a fixed $p$. The exact formula for $s$ gives the upper bound needed to descend. Bounding the height requires control in the opposite direction. A proof has to construct one $H_p$ independent of the Gaussian input and all prime multiplicities. A disproof would require one fixed positive $p$ for which every proposed multiplier fails.

[Three readings of a lifted square](THREE-READINGS.md) show how each leg and the height give separate ways to reconstruct the same height. They also give a counting bound and an equivalent question on the size of a quarter-turn input.
