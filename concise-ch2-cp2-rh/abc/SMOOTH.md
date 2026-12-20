# Counting sums with the same prime divisors allowed

**Ordinary abc remains open.** The [public result](AbcSmoothLaws.lean#L20) proves it on all sums for which $abc$ has at most two distinct prime divisors. It also gives a counting question equivalent to ordinary abc and bounds the count at every fixed positive degree.

## What is held fixed?

Write $a+b=c$ for a coprime positive sum of recovered counts and $r=\operatorname{rad}(abc)$. The earlier [multiplicity calculation](OCCURRENCES.md) controls the cost of recording exponents. Here we vary all three terms while keeping one common condition on their prime images. A positive count $x$ [is supported on $s$](AbcSmooth.lean#L19) if every prime dividing $x$ divides $s$. The [simultaneous test](AbcSmoothEntry.lean#L26) for $a,b,c$ is equivalent to $r\mid s$. A positive $s$ can have extra primes and repeated factors.

For positive $k$ put $l=k+1$. At each positive $s$ we [count ordered triples](AbcSmoothEntry.lean#L19) $(a,b,j)$ with the support and coprimality conditions above and

$$
0<j,\qquad j s^k<c^k\le s^{k+1}.
$$

In particular $s<c$, $j<s$ and $c\le s^2$. The upper inequality concerns the **chosen multiple** $s$. A sum failing at its own radical can pass at a larger multiple. The [listing comparison](AbcCensus.lean#L22) bounds the length of every listing with no shared triple across distinct index rows. Agreement of the three rows is the equality test. A [code](AbcSmooth.lean#L25) only needs to cover every value and recover its row from any valid index. Choosing a canonical representative or a unique index for each row is unnecessary.

## Two distinct primes suffice for an exact classification

[Removing the prime two](AbcSmoothFew.lean#L38) from $r$ leaves length at most one in this family. If nothing remains, the sum is $1+1=2$. Otherwise $r=2p$ with $p$ odd and prime. Pairwise coprimality forces a unit summand. The other two terms are consecutive, one supported on two and the other a power $p^j$.

* For odd $j$, the gap $p^j-p$ is divisible by $p^2-1$. Either neighbor $p\pm1$ contributes twice itself as a divisor of the gap. The corresponding neighbor of $p^j$ is supported on two. A proper divisor of such a count would still divide it after doubling. [Comparing the two divisibilities](AbcSmoothOddEqual.lean#L20) forces the neighbor to equal $p\pm1$.
* For even $j$, write $p^j=x^2$. If $x^2+1$ is supported on two, [the test modulo four](AbcSmoothSquare.lean#L20) forces $x=1$. In the other order both $x-1$ and $x+1$ are supported on two. The larger is at least twice the smaller, so $x\le3$.

The [only case with $c>r$](AbcSmoothException.lean#L22) is $1+8=9$, up to summand order and row agreement. [Direct construction](AbcSmoothNine.lean#L17) gives its radical six and length two. Consequently a positive coefficient $H$ works for **every** sum of this family at exponent $k$ [exactly when](AbcSmoothException.lean#L48) $9^k\le H6^{k+1}$. The [choice $2^k$](AbcSmoothException.lean#L73) works uniformly. The comparison $c>r$ alone says nothing about failure at a particular $k$. In the listing above, [any entry from this family](AbcSmoothLast.lean#L35) has $s=6$, because $6\mid s$ and $s<9$.

## How large can a listing be?

For each prescribed exponent $h$, [one threshold](AbcSmoothWidth.lean#L41) works for all larger $Y$ and all $0<s\le Y$. All positive $s$-supported counts up to $Y$ admit codes of width $W$ with $W^h<Y$.

1. Set $m=2h$ and $d=m+1$. The [extraction](AbcSmoothExtract.lean#L18) writes $x=q^d v$ with each exponent of $v$ at most $m$. Only this remainder has the cap. A [common ordering of the prime rows](AbcSmoothDigits.lean#L48) gives a base-$d$ code for $v$ of width $U=d^{\omega(s)}$. If $Y\le B^d$, the predecessor of $q$ fits below $B$. Combining the two readings gives $W=UB$.
2. The [distinct-prime bound](DISTINCT.md) gives $U^m\le A\operatorname{rad}(s)\le AY$ with fixed $A$. The proof supplies a $B$ with $Y\le B^d$ and $AB^m<Y$ above the threshold. Thus [$(W^h)^2<Y^2$](AbcSmoothPrice.lean#L17).
3. Apply this result at $Y=s^2$ with $h=4d$ for a new positive degree $d$. Both summands use the same codes. The combined [pair width](AbcSmoothPairs.lean#L23) $P=W^2$ satisfies $P^d<s$. For positive $X$ and labels with $j^d\le X$, the predecessor of $j$ fits below the largest $J$ with $J^d\le X$. [The resulting bound](AbcSmoothPairs.lean#L54) is $V=JP$ with $V^d<sX$.

For each fixed $d$ the threshold is independent of $k$ and $X$. The following consequences use the same listing test.

| Labels admitted | Bound for sufficiently large $s$ |
| --- | --- |
| $j^4\le s$ | [A bound $V$ with $V^2<s$](AbcSmoothCount.lean#L43) |
| $j^d\le s^{d-1}$ | [At most $s$ entries](AbcSmoothBorder.lean) |
| All labels | [A bound $V$ with $V^d<s^{d+1}$](AbcSmoothCount.lean#L18) |

The degree is fixed **before** the threshold. Sending $d$ to infinity for a given $s$ would interchange those quantifiers.

The [later count using all three terms](SUPPORT-COUNT.md) extends the linear estimate past every fixed power cutoff and bounds the possible pairs uniformly in the height scale.

## Why the linear bound would settle abc

[The exact open question](AbcSmoothLinear.lean#L17) is whether, for each positive $k$, some positive $T$ gives at most $s$ ordered entries **with all labels** for every $s>T$.

Suppose this holds. For a sum with $c^k>r^l$, [descend through multiples](AbcSmoothRound.lean) to obtain $p+r=s$ with $r\mid s$ and $p^l<c^k\le s^l$. If $s>T$ and $s>2lr$, let $U=s-lr$. The [earlier power comparison](AbcSpanBernoulli.lean) gives $s^l\le p^l+lr s^k$. [Cancelling the common term](AbcSmoothStep.lean#L19) gives $U s^k\le p^l<c^k$.

Every positive label through $U$ therefore occurs. Equal summands would force $1+1=2$, which fails the strict comparison $c^k>r^l$. Hence [both orders](AbcSmoothBoth.lean#L19) give a listing of length $2U>s$, contradicting the assumed bound. This [forces](AbcSmoothFill.lean) $s\le T$ or $s\le 2lr$. Since $r\ge1$, [the common coefficient](AbcSmoothBackward.lean#L21) can be taken to be

$$
C_k=(T+2(k+1))^{k+1}.
$$

Conversely, ordinary abc at exponent $8k$ gives $j^8<Hs$ using $r\le s$. For $s>H$ this implies $j^4\le s$. The [restricted square estimate](AbcSmoothTarget.lean#L33) now applies to all labels and implies the linear bound. Both directions are proved as implications. No threshold for the unrestricted linear estimate is supplied.

A disproof would require a realization of the locked input and a **single** positive $k$ admitting listings longer than $s$ at arbitrarily large $s$. Bounds at changing $k$, or a single small $s$ with many entries, leave the question open.

The support parameter, degrees and coding order are auxiliary choices quantified in the proofs. The proof uses the same [recovered counts](../number-theory/README.md) throughout. [The general theorem](AbcReturn.lean#L33) derives the conjunction before recording it. [The closed model](AbcModel.lean#L18) supplies an instance. See the [dependencies and audit](README.md#input-nonvacuity-and-trust) for inherited rules and model-only arithmetic.
