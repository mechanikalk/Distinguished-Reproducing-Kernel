# Repeated prime factors of the least input

A return at $x$ has gap $x^2$ from the unit. The [least input](FIRST.md) $X_j(Y)$ is the positive row dividing every input whose gap is divisible by every selected height through $Y$. Write $S_j$ for those heights $c=a+b$ admitting a positive coprime sum with $\operatorname{rad}(abc)^{j+1}<c^j$. That is the [internal four-reading test](AbcCommonHeight.lean#L28) in arithmetic notation.

## Which powers enter?

For each prime $p$ and each $n\ge0$, the [exact rule](AbcLayerPower.lean#L35) is

$$
p^{n+1}\mid X_j(Y) \quad\Longleftrightarrow\quad
\exists c\in S_j,\quad c\le Y,\quad p^{2n+1}\mid c .
$$

For example $1+8=9$ is selected at five. Three divides $X_5(9)$. A second copy of three would require a selected multiple of $27$ through nine. This conclusion does not require knowing every selected height through nine.

To see necessity, suppose $x=X_j(Y)$ contains $p^{n+1}$. Write $x=pq$. Then $p^{2n+1}$ divides both $x^2$ and $pq^2$. If a selected divisor $c$ of $x^2$ misses $p^{2n+1}$, its cofactor must contain $p$. [Cancel once](AbcLayerPower.lean#L18) to get $c\mid pq^2$ and again to get $c\mid q^2$. A bounded scan either finds the required height or shows that $q$ passes all tests, contradicting minimality.

Conversely, $p^{2n+1}\mid c\mid x^2$ gives $p^n\mid x$ by the [square calculation](AbcFanDivisor.lean#L21). Write $x=p^n q$. Cancellation gives $p\mid q^2$, hence $p\mid q$. The [simultaneous test](AbcLayerRead.lean#L29) checks each prime power of a positive divisor separately. All the witnesses share the same cutoff. They may use different selected heights.

For any $V$, if every prime of $b$ is one modulo $V$ and $b^{n+1}\mid X_j(Y)$, then

$$Y\le V^{2n+1} \quad\Longrightarrow\quad b=1.$$

Indeed each such prime is larger than $V$. This [extends the initial range](AbcLayerPrefix.lean#L21) for each additional copy.

## Holding one product fixed

The [earlier product](PRIME-CHANGES.md) came from the two squarings of the same primitive sum. The outer squaring makes successive contributions coprime. The inner squaring squares the height and doubles the index plus one. We now keep the [actual factors of the product](AbcFirstGrowth.lean#L39), including the witnessing sums with even first summand. This lets us apply the inner squaring again to each of them.

For positive $Y,B$ and index $h$, [test one product](AbcLayerSequence.lean#L21) by asking whether

$$
 B^r\mid X_j(Y^{2r})\qquad
 \text{for every }r=2^t,\ t\ge0,\quad j+1\ge 2r(h+1).
$$

Lean uses the equivalent prime-power readings above. At $r=1$ the condition already requires $B\mid X_{2h+1}(Y^2)$. At $r=2$ it requires $B^2\mid X_{4h+3}(Y^4)$. The input can change between these tests. The base $B$ is fixed.

For every selected $c$ at positive $k$, take any $E\ge0$ and put
$$P=2^{3E+1},\qquad K=P(k+1).$$
For every $V=4\cdot2^s$ and $h$ with $h+1\ge KV$, [Lean constructs](AbcLayerForce.lean#L20) $Y\ge c$ and a **single** $B>Y^E$ passing all these tests. Every divisor of $B$ is one modulo $V$.

The [construction before taking a square root](AbcRayForce.lean#L40) supplies a product of coprime heights $C\le Y$ at a common index $J\le h$. Each $C^{2r}$ is selected at index $2r(J+1)-1$ by the inner squarings and remains selected at $j$. Hence $C^{2r}\mid x^2$ for any passing input through $Y^{2r}$. This gives $C^r\mid x$. The [coprime product rule](AbcLayerProduct.lean#L21) combines these divisors, and the [index comparison](AbcLayerSequence.lean#L30) works for every allowed later index. The same construction still gives the [original interval result](AbcFirstGrowth.lean#L46).

## What all degrees force together

For **any** $B$ passing all degrees, [every prime power](AbcLayerPeak.lean#L46) $a=p^m\mid B$ satisfies $a\le Y$. When $m>0$, the power rule at degree $r$ gives a selected height divisible by $p^{2rm-1}$ through $Y^{2r}$. Therefore

$$
 a^{2r}\le p\,Y^{2r}.
$$

A single degree loses a factor $p$. To remove it, suppose $a>Y$. The [count induction](AbcLayerLimit.lean#L18) gives $T Y^T\le Y a^T$ for $T=2r$. Take $r=2^{pY}$. Then $T>pY$ while the two inequalities give $T Y^T\le pY\cdot Y^T$. Cancellation is impossible. This [finite comparison](AbcLayerLimit.lean#L59) uses only positive counts and their operations.

Let $t=\omega(B)$ be the length of the radical. If the primes of $B$ are one modulo $V$, the [unconditional bounds](AbcLayerSize.lean#L22) are

$$
 B\le Y^t,\qquad tV<Y.
$$

The [first inequality](AbcLayerBound.lean#L19) removes a full prime power at each step. The exponent of that prime can be arbitrarily large. For the [second inequality](AbcLayerWidth.lean#L58), the distinct primes give distinct positive positions $(p-1)/V$. If $Y\le tV$ all those positions would be below $t$, contradicting the recovered counting rule. In particular, $Y\le (E+1)V$ gives $B\le Y^E$.

[Starting with nine](AbcLayerNine.lean#L31) produces, for every $E$, an instance with $E<t$ and $tV<Y$ at every permitted $V,h$ once $K=6\cdot2^{3E+1}$. Taking larger exponents makes $Y$ arbitrarily large by $EV<tV<Y$. Thus no single threshold works across all scales, even for a fixed smaller exponent. This example varies the scale. It does not provide unbounded examples at one fixed index.

## Which degrees need checking?

[One sufficiently large degree](AbcLateRange.lean#L51) detects exactly the prime power cutoff on odd products. For $V\ge2$ a product with all primes one modulo $V$ is odd. For each such candidate $a\le Y$, only the powers of two below $a^2$ at the first index need testing. [A finite scan](FINITE-POWERS.md) now determines one row whose divisors are all passing products, even those exceeding $Y$.

## The open step

The [remaining comparison](AbcLayerTest.lean#L19) is equivalent to ordinary abc.

* Choose one positive $E$.
* For every positive $K$, find $V=4\cdot2^s$, a positive $h$ with $KV\le h+1$, and a positive $Z$.
* For every $Y>Z$ and positive $B$ whose divisors are one modulo $V$, show that passing every degree forces $B\le Y^E$.

[Uniform abc implies this comparison](AbcLayerTest.lean#L30) already at $E=1$. For $j=2h+1$ the least input stabilizes. Use the first degree and take the cutoff at the square of the stabilized input.

[In the reverse direction](AbcLayerTest.lean#L60), fix any positive $k$ and take $K=2^{3E+1}(k+1)$. A selected $c>Z$ would give $Y\ge c$ and $B>Y^E$ passing every degree for the chosen $V,h$. Hence every selected height is at most $Z$, and the [original transfer](AbcTail.lean#L85) supplies $C_k=Z^k$.

The available exponent $t$ depends on the product. Its bound $tV<Y$ still grows with $Y$ at fixed $V$. The proof needs a fixed degree bound on the size of the product. Bounding the number of primes would suffice, but the comparison allows the number to grow.
