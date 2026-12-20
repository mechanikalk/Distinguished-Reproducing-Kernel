# How many powers fit between two terms?

Let $a+b=c$ be a positive coprime sum and $r=\operatorname{rad}(abc)$. An integer power interval gives a sufficient test for the abc inequality. The test uses the distance **between the bases**, which can be larger than one.

Fix a positive $k$ and put $l=k+1$. If there are counts $p<q$ with

$$b\le p^l,\qquad q^l\le c,\qquad a\le(q-p)r,$$

then **$c^k\le r^{k+1}$**. There is no restriction on prime multiplicities. The two summands can be taken in either order. In particular, the difference between the endpoints may be the smaller summand.

[The public statement](AbcSpacingLaws.lean#L19) also gives a common coefficient for a wider test using the next degree and one fixed factor per distinct prime. It leaves open whether one factor works for all sums.

## The spacing calculation

The question comes from two readings of the same recovered count. In one reading $a$ is the distance from $b$ to $c$. In the other, compare two products obtained by iterating multiplication the same number of times. Use any degree $d=j+1$ and [measure the distance](AbcSpanBound.lean#L19) $g$ with $p+g=q$. The test asks whether $b\le p^d$, $q^d\le c$ and $a\le gh$ hold together, with $g$ positive. The allowance $h$ is initially arbitrary. This test contains no primes or abc inequality.

The inequalities $p\le q$ and $p^j\le q^j$ give $qb\le qp^d\le pq^d\le pc$. Since $qc=qb+qa=pc+gc$, [the same products](AbcSpanGap.lean#L17) give $gc\le qa$. Now $qa\le qgh$. Cancel $g$ and raise $c\le qh$ to degree $d$ to get

$$c\,c^j\le q^d h^d\le c\,h^d.$$

[Cancellation](AbcSpanPower.lean#L17) gives $c^j\le h^d$. Taking $j=k$ and $h=r$ gives the first test.

For example, take $k=3$ and
$$
a=2^{11}\cdot 11=22528,\qquad b=3^2\cdot5^5=28125,\qquad c=37^3=50653.
$$
Here $r=2\cdot 3\cdot5\cdot11\cdot37=12210$. Both $b$ and $c$ have a prime cube as a divisor. The smaller summand exceeds $r$, so a test allowing only one step would fail. But $b\le 13^4=28561$ and $15^4=50625\le c$ leave two steps. Since $22528\le2\cdot12210$, the estimate gives $50653^3\le12210^4$. These ordinary integer computations illustrate the test and supply no data to Lean.

## How changing the scale affects the test

The interval may contain fewer than two powers. To revisit this choice, multiply each term by one positive count $m$. Look for two powers in $[mb,mc]$, with an allowance $t$ satisfying $ma\le gt$. Now test

$$t^d\le m^j h^d.$$

[AbcPowerRoom](AbcSpanRoom.lean#L18) asks for the same $m$ in all these comparisons. The previous argument gives $(mc)^j\le t^d$. [Cancel $m^j$](AbcSpanScale.lean#L17) to recover $c^j\le h^d$. The original test is included by [taking $m=1$](AbcSpanRoom.lean#L36).

**Every sum supplies a scale with two powers.** For the [explicit construction](AbcSpanSource.lean#L20), take $m=d^d c^j$, $q=dc$, $p+a=q$. Then $q^d=mc$ and $d q^j=m$. [Induction by one multiplication](AbcSpanBernoulli.lean#L18) gives $q^d\le p^d+dq^j a=p^d+ma$. Cancelling $ma$ gives $mb\le p^d$. Here $g=a$ and $t=m$ meet the distance condition exactly. The outstanding comparison is $m^d\le m^j h^d$, equivalently $m\le h^d$. For this explicit scale that would require $d^d c^j\le h^d$. Other scales can be cheaper. No choice of scale is part of the datum.

## One common coefficient

Fix any positive count $F$. For each sum, let $\omega$ be the factor length of its radical and set $h=F^\omega r$. Ask for [the scaled test](AbcSpanUniform.lean#L21) at $j=k+1$, $d=k+2$. [One coefficient $H$](AbcSpanUniform.lean#L32) works at index $k$ for **every** sum passing that test, regardless of the scale, the two powers, and the number or multiplicities of the primes.

Indeed, put $s=kd$. [The distinct-prime estimate](AbcPerPrime.lean#L32) supplies $H$ before seeing the pair, with $h^s\le H r^{s+1}$. [Combining the two comparisons](AbcSpanIndex.lean#L19) uses $s+1=(k+1)^2$ and gives

$$(c^k)^{k+1}\le h^s\le H r^{(k+1)^2}\le (H r^{k+1})^{k+1}.$$

Order reflection for positive powers yields the required $c^k\le H r^{k+1}$.

[AbcSpanAll](AbcSpanUniform.lean#L25) asks whether for each positive $j$ a single $F$ works in the scaled test for **all** pairs. [This is equivalent](AbcSpanUniform.lean#L53) to ordinary abc. The reverse implication uses the common coefficient just proved at $j=k+1$. In the forward direction, a putative abc coefficient $H$ at $j$ gives $F=dH$. Each triple has at least one prime because one term is even. Thus $(F^\omega r)^d\ge d^d H r^d\ge d^d c^j$, enough for [the explicit scale](AbcSpanReady.lean#L44).

The first open step is to supply this common $F$ and admissible scales without using the abc estimate. In particular, existence of two powers after a dilation alone says nothing about the required cost. The [locked theorem](AbcReturn.lean#L33) records the construction, restricted estimates and equivalence. [The closed instance](AbcModel.lean#L18) uses the same result. See the [verification and foundation details](README.md#verification).
