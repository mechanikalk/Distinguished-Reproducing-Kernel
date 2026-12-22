# One Gaussian square per selected height

[Ordinary abc](AbcPoint.lean#L79) asks for a coefficient common to all sums at each positive index. The [column identification](IDENTIFICATION.md#one-column-of-the-original-relation) already places this question inside the original relation. Here we ask how much of a quarter-turn return would suffice to witness the same fact.

For $a+b=c$ positive and coprime put $r=\operatorname{rad}(abc)$. Call $c$ **selected at $k$** if some such sum has $c^k>r^{k+1}$. The [four readings](AbcCommonHeight.lean#L28) recover exactly these heights. We will require a single output $N(x)=x^2+1$ to cover **one** square for each selected height. We can already do this through every cutoff. Finding an output that works independently of the cutoff remains open.

## What is determined by the two summands?

For unequal summands, use the following pairs of parameters on the two axes of the [existing Gaussian construction](SQUARES.md). Using the summands symmetrically is a choice of observation. Once it is made, [exchanging the summands](AbcMirrorConstruct.lean#L86) or [changing their row representatives](AbcMirrorCompare.lean#L21) preserves both the lifted height $K$ and its radical $s$. The proof works with sums, products and row agreement. Halves below abbreviate counts whose doubles are the specified rows.

| Original pair in increasing order | Parameters of the square | $h$ | $z$ | $u=ch$ | $v$ |
| --- | --- | --- | --- | --- | --- |
| [Opposite parity](AbcMirrorConstruct.lean#L22) | $a,b$ | $b-a$ | $a^2+b^2$ | $b^2-a^2$ | $2ab$ |
| [Both odd](AbcMirrorConstruct.lean#L58) | $(b-a)/2,(a+b)/2$ | $(b-a)/2$ | $(a^2+b^2)/2$ | $(b^2-a^2)/2$ | $ab$ |

In the first row, $a+(b-a)=b$ gives the [coprime sum with odd gap](AbcMirrorPair.lean#L18) required by the earlier lift. In the second, the [two halves](AbcMirrorOdd.lean#L18) differ by the odd count $a$ and sum to $b$. Any prime common to the halves would divide both original terms. In this case we exchange the two resulting legs. The equal coprime case is $1+1=2$ and cannot fail the comparison with a positive coefficient.

In either case the same [primitive square](AbcMirrorImage.lean#L22) gives
$$u^2+v^2=K=z^2,\qquad ch<z,\qquad z\le c^2\le 4z.$$
The prime divisors of $v$ are exactly those of $ab$. When $v=2ab$, the factor two already divides a summand. Hence the [radical calculation](AbcMirrorSupport.lean#L30) gives
$$s=\operatorname{rad}(uvz)=\operatorname{rad}(rhz).$$
This allows every multiplicity. In particular $s$ divides $rhz$. [Multiplying by the original height](AbcMirrorImage.lean#L69) gives the strict comparison
$$cs\le crhz<rz^2=rK.$$
Thus the ratio of height to radical increases strictly on this square.

## How a failed comparison transfers

Fix a recovered index $k$ and any positive proposed coefficient $d$. Set $p=4k+3$ and $q=p+1=4(k+1)$. The [transfer theorem](AbcMirrorFailed.lean#L21) fixes $p$ and $d^4$ before the summands. It gives
$$c^k>d\,r^{k+1}\quad\Longrightarrow\quad K^p>d^4s^{p+1}.$$

Indeed, if $K^p\le d^4s^{p+1}$, the [power calculation](AbcMirrorPower.lean#L20) uses $K\le c^4$ and $cs<rK$ to obtain
$$(c^k)^4K^q\le c^qK^p\le d^4(cs)^q\le d^4(rK)^q.$$
Cancel $K^q$ and reflect the order of fourth powers. At $d=1$ the coefficient remains one. The index changes, so iteration alone gives no bound at a fixed index.

For example, $1+8=9$ qualifies at $k=5$ since $9^5>6^6$. Its square is
$$63^2+16^2=65^2=4225,\qquad s=2730,\qquad 9s=24570<25350=6K.$$
The output $268^2+1=17K$ covers this square. The odd pair $7+9=16$ gives the same square with the legs exchanged, using half-gap one and half-sum eight. Its radical is $42$, so this second sum never fails the unit comparison. This is why the [choice of a square](AbcMirrorChoice.lean#L20) retains the original failing decomposition. The numbers illustrate the formulas and supply no inputs to Lean.

The even leg $w$ of the square supplies another reading. Both $z+w$ and $z-w$ are squares. [Following both powers](PRIME-CHANGES.md#the-two-powers) through further squarings constrains every prime divisor of the resulting heights.

## Two equivalent tests on the return

Write $P(k,Y,x)$ for the [following test](AbcMirrorReturn.lean#L20). For every selected $c\le Y$, some failing decomposition of $c$ has its own square $K$ dividing $N(x)$. This allows different choices at different heights, and covers each height only once even when several decompositions qualify.

The [public laws](AbcMirrorLaws.lean#L20) identify each of these two assertions with ordinary abc.

* At each positive $k$, [one output](AbcMirrorShort.lean#L53) covers a square for every selected $c$. The output precedes $c$ and the choice of square.
* At each positive $k$, [some threshold](AbcMirrorShort.lean#L44) $Z$ suffices so that for every $Y>Z$ there is an $x$ with $P(k,Y,x)$ and $4x\le Y^2$. The input may depend on $Y$.

To prove the first assertion from abc, use the [common output for the earlier lifts](AbcTriUniform.lean#L49) at $4k+3$. Every selected original height [supplies a square](AbcMirrorChoice.lean#L39), and [the same square qualifies](AbcMirrorChoice.lean#L31) at that index. A single output with input $x$ gives the second assertion with $Z=4x+1$.

Conversely, for every covered $c$ we have $z>1$ and $z^2\mid x^2+1$. The [lower bound on the input](AbcMirrorShort.lean#L20) gives $c^2\le4z<4x$. If $c>Z$ were selected, use the second assertion at $Y=c$ to get $4x\le c^2$, a contradiction. The [threshold theorem](AbcTail.lean#L85) now gives $C_k=Z^k$ for all sums.

## What the datum supplies so far

For each positive $k$ and all sufficiently large $Y$, [one input](AbcMirrorReturn.lean#L75) passes through every cutoff $h\le Y$ with
$$x<(Y^4)^V,\qquad V^2<Y.$$

1. The [count of selected heights](QUIET.md) bounds their number through $2Y$ by such a $V$.
2. For each selected $c\le Y$ the [square is at most $Y^4$](AbcMirrorChoice.lean#L61). [Induction on the cutoff](AbcMirrorProduct.lean#L18) builds a product $U$ of one representative per occupied height with $U\le (Y^4)^V$. The empty product is one. The construction needs no choice principle.
3. Every chosen $K$ divides $U$ and divides some full return. The [finite return theorem](AbcReturnPrefix.lean#L59) supplies one return covering all attainable moduli through $U$. [Reducing its input modulo $U$](AbcMirrorReturn.lean#L27) retains each required divisibility and gives $x<U$.

The ceiling $Y^4$ is for lifted heights. The count concerns original heights through $Y$. The [earlier test](THREE-READINGS.md) ranges over all selected lifted heights. The bound here still permits $4x>Y^2$. The common output at each fixed index remains the missing assertion.
