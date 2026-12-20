# What changes when each occurrence of a prime counts?

**Ordinary abc remains open.** This branch controls the cost of keeping the multiplicities in a second measurement. It gives one coefficient for a [restricted family of heights](#a-family-with-one-coefficient) and an [equivalent question](#the-remaining-estimate) for arbitrary sums.

Write $n=abc$, $a+b=c$, $r=\operatorname{rad}(n)$ and $ru=n$. The summands are positive and coprime. Most results here apply to every positive $n$, independently of a sum. All products, powers, differences, divisibility tests and prime counts below refer to the recovered rows. Equalities of outputs mean row agreement.

## Two readings of the same count

The [three images](README.md#what-the-three-images-determine-together) select $u$ as the generator of accepted gaps at multiplier $r$. Does retaining every occurrence of each prime select the same row?

For a prime $p$ occurring $j_p$ times in $n$, removing any one copy leaves the same quotient $x$ with $px=n$. We [sum those copies](AbcOccurrenceMotion.lean#L18) to get $j_p x$. We then consider the least family containing zero and these contributions and closed under count multiples and differences that stay in the counts. This choice of measurement is exploratory. It uses no radical, height inequality or prescribed generator in its definition.

For $n>1$ the family [consists exactly of the multiples](AbcOccurrencePrincipal.lean#L29) of one positive count $g$. The proof keeps the multiplicities measured at $n$ while adjoining one prime at a time. The recovered Bézout relation realizes each successive common divisor by an allowed difference. For $n=1$ the family contains only zero.

Every contribution is a multiple of $u$. Dividing the generator by $u$ [forces the correction](AbcOccurrenceFactor.lean#L25)

$$g=uh,\qquad h=\gcd_{p\mid n}\bigl(j_p(r/p)\bigr).$$

The [construction](AbcOccurrenceData.lean#L27) and [uniqueness proof](AbcOccurrenceData.lean#L50) give $r,u,g,h$ together. For any [gap probe](AbcGapProbe.lean#L19) at $r$ with gap $d$ and outputs $i,j,k$, [the comparison](AbcOccurrenceLaws.lean#L22) gives

$$hd\text{ belongs to the family}\quad\Longleftrightarrow\quad a\mid i,\ b\mid j,\ c\mid k.$$

Indeed $uh\mid hd$ is equivalent to $u\mid d$. The earlier result supplies a probe at every count $d$.

## Exactly when the generators differ

* If $p\mid n$, then $p\mid h$ exactly when $p\mid j_p$. All contributions other than the one at $p$ retain a copy of $p$ from $r$.
* For $p\mid n$ and $i\ge0$, the [full power test](AbcOccurrenceValuation.lean#L19) says $p^{i+1}\mid h$ exactly when $p^{i+1}\mid j_p$ and $n$ is a $p^i$-th power.
* For any positive $s$ coprime to $r$, [divisibility of $h$ by $s$](AbcOccurrenceCommon.lean#L31) is equivalent to $s$ dividing every positive multiplicity. [Power extraction](AbcOccurrencePower.lean#L19) identifies this with $n=x^s$ for some count $x$.

Consequently [the generators agree](AbcOccurrenceExact.lean#L20) precisely when no prime in $n$ divides its own multiplicity and no prime outside $n$ is an exponent in a perfect power representation of $n$. For example, the sum $1+3=4$ has $n=12$, $r=6$ and $u=2$. The two contributions are $12$ and $4$, so $g=4$ and $h=2$. This arithmetic example illustrates the test.

## One bound for arbitrary multiplicities

A [common multiple](AbcOccurrenceCover.lean#L17) is any count divisible by every positive $j_p$. Its [least positive value](AbcOccurrenceMinimum.lean#L24) in the divisibility order is $L$, starting at the unit for the empty family. At each step the recovered residual specifies the least factor needed to accommodate a new multiplicity. The [two-way divisibility test](AbcOccurrenceMinimum.lean) forces the result up to rows.

If $t$ is any common multiple and $n>1$, [the contributions generate $ut$](AbcOccurrenceRealize.lean#L21). For each $p\mid r$, the count $(r/p)ut$ is a multiple of $j_p(n/p)$. The cofactors $r/p$ together generate the unit by the squarefree radical calculation. Hence $uh\mid ut$, so $h\mid t$, in particular $h\mid L$.

For every positive $k$ there is a positive $B_k$ independent of $n$ with

$$L^k\le B_k u,\qquad h^k\le B_k u\quad(n>1).$$

1. Put $j_p=i+1$ and divide $i$ by $k$ with quotient $q$. Then $i+1\le k(q+1)\le kp^q$. This gives the [local estimate](AbcOccurrenceCost.lean#L41) $j_p^k\le k^k p^i$.
2. [Removing whole prime powers](AbcOccurrenceProduct.lean#L58) constructs a common multiple $T$ with $T^k\le (k^k)^{\omega(n)}u$, where $\omega(n)$ counts distinct primes. The [bound per distinct prime](AbcCharge.lean#L71) pays for the first factor with a constant times $r$. Thus $T^k\le H_k n$ for every positive $n$.
3. For the [sharper comparison](AbcOccurrenceSharp.lean#L21), use this result at $2k$ on $v=u\operatorname{rad}(u)$. At all primes in $u$ the multiplicities of $v$ and $n$ agree. [Every omitted prime](AbcOccurrenceReduce.lean#L17) has multiplicity one. Thus the common multiple obtained for $v$ also works for $n$. Its $2k$-th power is at most $H_{2k}v\le H_{2k}u^2$. Comparing squares gives the claim since $L$ divides this multiple. This construction also works at $n=1$ with $L=u=1$.

## A family with one coefficient

For any fixed positive $D$, define $Z=D^{\omega(n)}L$ as shorthand. Applying the distinct-prime bound with base $D^k$ supplies $(D^{\omega(n)})^k\le A_{D,k}r$. The [joint estimate](AbcOccurrenceWeight.lean) multiplies this by the bound on $L^k$ to give

$$Z^k\le A_{D,k}B_k n.$$

For fixed positive $D,q$ and a count $k$, [one coefficient](AbcOccurrenceRange.lean#L26) works for every coprime sum satisfying

$$c\le r Z^q.$$

To see this, take the joint estimate at $4q(k+1)$ with coefficient $H$. Since $n\le cn\le c^4$, comparison of fourth powers gives $(Z^q)^{k+1}\le H c$. Raise the displayed restriction to $k+1$ and [cancel $c$](AbcOccurrenceTransfer.lean#L19) to get $c^k\le H r^{k+1}$. The proof allows arbitrarily large multiplicities. It has no conclusion for sums failing that restriction at the fixed $D,q$.

## The remaining estimate

[AbcOccurrenceBound](AbcOccurrenceBound.lean#L19) asks, for each positive $k$, for a single $H_k>0$ such that for every coprime sum some positive member $m$ of the occurrence family satisfies

$$m^k\le H_k c(ab)^k.$$

This question contains no radical. The [public laws](AbcOccurrenceLaws.lean#L37) give its equivalence to ordinary abc over the full range of exponents.

* [From the occurrence bound](AbcOccurrenceBound.lean#L31), take exponent $k+1$ and use $u\mid m$. Cancelling positive factors in $ru=abc$ gives $c^k\le H_{k+1}r^{k+1}$.
* [From ordinary abc](AbcOccurrenceForward.lean#L21), take the estimate at $4k-1$ to bound $u^{4k}$ by $C_{4k-1}c(ab)^{4k}$. Use the bound on $h^{4k}$ by a constant times $n$ and $cn\le c^4$. Comparing fourth powers supplies the required member $m=g$.

The unresolved step is to make a positive member small enough relative to $ab$ for **every** sum at each fixed exponent. The bound on $h$ controls only the change between the two measurements. It leaves the size of $u$ relative to $ab$ unresolved.
