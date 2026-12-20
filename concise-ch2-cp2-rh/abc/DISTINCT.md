# A fixed factor for each distinct prime

The [radical](AbcRadical.lean#L18) and the [prime tally](../number-theory/CountFactors.lean#L24) already apply to the same positive count. Write $r=\operatorname{rad}(n)$ and $j=\omega(n)$ for the length of $r$. The tally visits a prime once per occurrence. [Every prime in the radical occurs just once](AbcSingleStrip.lean#L39), so $j$ counts distinct prime images containing $n$. The original multiplicities can be arbitrary.

The [public laws](AbcDistinctLaws.lean#L19) answer two questions. How much can the height grow if each distinct prime contributes a fixed factor? If that factor is allowed in the abc estimate, is the resulting question any easier?

## A bound independent of the input

For every counting row $D$ there is a positive row $B_D$ such that for **every** positive $n$,

$$D^{\omega(n)}\le B_D\,\operatorname{rad}(n).$$

[Choose a common multiple](../number-theory/CountInfinitude.lean#L18) $M$ of the positive counts up through $D$ and take $B_D=M^D$. The [proof](AbcCharge.lean#L19) follows the actual prime visits of $r$. For the current product $a$ of length $i$, retain a divisor $t$ of both $a$ and $M$ with

$$D^i\le a\,t^D.$$

At the unit take $t=1$. When the next prime is $p$ there are two cases.

* If $D\le p$, replace $a$ by $pa$ and keep $t$.
* If $p<D$, then $p\mid M$. [Removing the last visit](AbcSingleStrip.lean#L18) shows $p\nmid a$. Hence $p\nmid t$ and [Euclid's lemma](AbcSmallPrime.lean#L37) gives $pt\mid M$. Replace $t$ by $pt$. The [inequality $D\le p^D$](AbcSmallPrime.lean#L18) supplies enough for the additional factor.

The [last comparison](AbcCharge.lean#L71) uses $t^D\mid M^D$. The choice of $M$ need not be unique. One witness works for all inputs including the empty tally at $n=1$.

Apply the result with $D^k$ and [interchange the two indices](AbcPerPrime.lean#L17). For every fixed positive $D$ and every $k$ the [resulting bound](AbcPerPrime.lean#L32) is

$$(D^j r)^k\le B_{D^k}\,r^{k+1}.$$

## An unconditional class of sums

Take $a+b=c$ with $a\le b$, and now $n=abc$. For any positive divisor $x\mid n$, write $s=\operatorname{rad}(x)$ and $j=\omega(x)$. If $b\le D^j s$, then [the same multiplier works across the class](AbcLargeTerm.lean#L44),

$$c^k\le 2^k B_{D^k} r^{k+1}.$$

Indeed $c\le2b$ and $s\mid r$. No multiplicity bound on $a,b,c$ is assumed. Taking $x=b$ checks whether $b/\operatorname{rad}(b)\le D^{\omega(b)}$. Taking $x=n$ gives the more permissive comparison with all distinct primes. Neither condition is known to cover every sum with one fixed $D$.

For each $j$ the [examples](AbcLargeExamples.lean#L19) construct a squarefree $x$ of length $j$, set $b=D^j x$ and take $a=1$. At each step [a prime above the previous product](AbcLengthSupply.lean#L17) supplies a fresh visit. In particular, fixing $D=2$ lets the multiplicity of two grow without bound while the same multiplier works. The proof makes no assumption on the factorization of $c$.

## The exact remaining question

[Allow one common factor per prime](AbcDistinct.lean#L19). For each positive $k$, does some positive $D_k$ satisfy

$$c^k\le D_k^{\omega(abc)}r^{k+1}$$

for every coprime positive sum? The [equivalence](AbcDistinct.lean#L60) is proved in both directions.

* Ordinary abc supplies $D_k=C_k$. At least one prime occurs, since [two divides $abc$](AbcTwoHits.lean#L18).
* Conversely, choose $D_{2k}$ before seeing the sum. Then $c^{2k}\le B_{D_{2k}}r^{2k+2}$. Since $B\le B^2$ for positive counts, [comparison of squares](AbcSpend.lean#L19) yields $C_k=B_{D_{2k}}$.

No such $D_k$ has been supplied in general. The first bound controls a cost that depends on the number of distinct primes. It gives no universal estimate on the cost caused by repeated visits.

## The family that misses the gap tests

Consider the specific [squaring sequence](AbcOddChain.lean#L20)

$$u=2^i,\qquad c=9^u,\qquad 1+b=c,\qquad b=8uv.$$

The [construction](AbcOddChain.lean#L27) supplies $v$ odd and positive and proves $i\le j=\omega(v)$. The [values are unique by rows](AbcChainLaws.lean#L18). At $i=0$ the predecessor is $8$ and $v=1$. At each step $c$ becomes $c^2$, and $b$ becomes $b(c+1)$. Write $b=4q$ and $c+1=2t$. Then $t=2q+1>1$ and

$$t^2=b(q+1)+1.$$

[This identity](AbcOddStep.lean#L18) forces $t$ coprime to $b$. The new odd component $vt$ therefore has [at least one more distinct prime](AbcOddLength.lean#L17) and the power of two in $b$ doubles.

Write $s=\operatorname{rad}(v)$ and $r=\operatorname{rad}(bc)$. On these same rows [the radicals satisfy](AbcOddPoint.lean#L20) $s\mid r\mid 6s$. For any count $L$ with $6L\le i$, the [linear comparison](AbcOddReverse.lean#L41) gives $Lr<c$. In particular, at every $i\ge54$ the sum satisfies $9r<c$. All the [allowed gap tests](ITERATION.md#one-family-misses-all-the-allowed-tests) miss a small gap for every $k\ge2$. The [public proof](AbcChainLaws.lean#L64) gives these assertions for the same $b,c,v,s,r$.

The factor $u$ is now controlled. For every fixed $K$ the [bound on the index](AbcOddTransfer.lean#L19) gives

$$u^K\le (2^K)^j\le B_{2^K}s.$$

This removes the cost of the repeated twos in $b$ at a change of index. More precisely,

* If $v^{2k}\le H s^{2k+1}$, then $c\le16uv$ gives [the forward estimate](AbcOddTransfer.lean#L44) $c^k\le16^k B_{2^{2k}}H r^{k+1}$.
* If $c^k\le H r^{k+1}$, then $v\le c$ and $r\mid6s$ give [the reverse estimate](AbcOddReverse.lean#L18) $v^k\le6^{k+1}H s^{k+1}$.

Consequently a uniform estimate on the sequence is equivalent to a uniform estimate on its odd parts against their own radicals. For any fixed positive $D$, [one multiplier is supplied](AbcChainLaws.lean#L34) for every step satisfying $v\le D^j s$. [Comparison of successive heights](FRESH.md) separates those odd parts into coprime factors $t_i=(c_i+1)/2$. Uniformity for the individual $t_i$ suffices and is necessary. Their prime repetitions still lack a general bound. The unrestricted estimate remains open even for this sequence.
