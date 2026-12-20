# A count depending only on the number of allowed primes

**Ordinary abc remains open.** The [public laws](AbcParcelLaws.lean#L19) give an unconditional count in every interval $Y\le c\le Y^2$. They also isolate one label whose eventual absence at each fixed exponent would prove abc.

## What the simultaneous tests give

Fix any positive count $s$. Let $t$ be the recovered factor length of $\operatorname{rad}(s)$, so $t$ counts distinct prime rows. Define

$$
F=2^{21},\qquad H=F^t,\qquad s=HJ+v,\quad 0\le v<H.
$$

The [base](AbcParcelBand.lean), [readings and uniqueness](AbcParcelRead.lean) supply these rows and $J+1$ from the unit and $s$. The bound uses one explicit coding method. The constant 21, prime order and code assignments are choices in the proof. No optimality or uniqueness of the coding method is claimed.

| What is counted up to row agreement | Bound |
| --- | --- |
| Ordered positive coprime sums $a+b=c$ supported on $s$ with $Y\le c\le Y^2$ | $H$, for every independent positive $Y$ |
| [Ordered entries](AbcSmoothEntry.lean#L19) $(a,b,j)$ with positive $j$ and $j s^k<c^k\le s^{k+1}$ | $Hs$, for every positive $k$ |
| Those entries with $j\le J$ | $s$, for every positive $k$ |
| Rows $(a,b,k)$ with **some** entry satisfying $s^k<j^{k+1}$ | $H$, across **all** positive $k$ at once |

All counts in the table concern ordered coprime positive sums $a+b=c$. Each prime of each of the three terms must divide $s$. Equivalently, $\operatorname{rad}(abc)\mid s$. Prime multiplicities are unrestricted. The last count forgets the number of labels attached to the same pair and exponent. It cannot by itself bound the full labelled count by $s$.

## Why record only divisors?

The [previous count](SMOOTH.md) recovered each summand independently. That accounted for all its prime multiplicities before using addition. Here the [cross-product comparison](AbcSlopeCross.lean) lets us leave out part of every term. Its hypotheses require three common divisors of two sums and bounds on both cross products. This makes the following choice possible.

For $t>0$, take the adjacent bases $B$ and $E=B+1$ with

$$
B^{3t}\le Y<E^{3t}.
$$

Set $W=B^t$. Then $W^3\le Y$ and $Y^2<E^{6t}$. The [construction](AbcParcelWindow.lean) uses both inequalities from the same choice of $B$.

For any positive $s$-supported term $a\le Y^2$ we can write $a=xA$ with $A\le W$ and put the retained divisor $x$ in a collection with codes below $2^{7t}$. The [recursion](AbcParcelTree.lean) proves more generally that a support of length $i$ and ceiling $E^m$ require at most $i+m$ binary digits when the complementary factor may be as large as $B^i$.

1. Pick a prime $p$ of the support and the [first power $D$ of $p$ exceeding $B$](AbcParcelSplit.lean). Use that same $D$ for the entire collection.
2. If the full $p$-part of the term is at most $B$, move it into the complementary factor. The remaining support has length $i-1$. The complementary factors together cost at most $B\cdot B^{i-1}$.
3. Otherwise $D$ divides the term. Retain $D$ and continue with the quotient, which is at most $E^{m-1}$ since $D\ge E$. All $i$ support primes remain available.
4. [One binary digit](AbcParcelJoin.lean) separates these branches. Either branch reduces $i+m$ by one. A unit support or unit ceiling leaves only the unit. When $t=0$, the same unit case works without taking a root of degree zero.

The code relation covers every input. Equal codes determine the same retained divisor up to rows. The proof needs neither a unique code for a row nor a choice of representatives.

Suppose two sums have the same three codes. Write them as

$$
xA+yB'=zC,\qquad xI+yJ'=zK,
$$

with all six complementary factors at most $W$. The first height gives $W^3\le zC\le zW$, hence $W^2\le z$. Both cross products $xyAJ'$ and $xyB'I$ are therefore at most $xyz$. Their difference is divisible by $xyz$ since the sums are coprime and have the three common divisors. Both products are positive, so their gap is strictly smaller than $xyz$ and must vanish. [The two reduced pairs agree](AbcParcelCross.lean). Thus [three codes](AbcParcelTable.lean) suffice, giving $(2^{7t})^3=H$ possibilities.

## How the cutoff improves

For a positive label $j$, append the pair code $i<H$ to $j-1$. [Division](AbcParcelList.lean) recovers the label and the code from $H(j-1)+i<Hj$. At $Y=s$, the two power comparisons imply $s<c\le s^2$ and $j<s$. Taking $Hj\le Hs$ bounds the full listing by $Hs$. When $j\le J$, we have $Hj\le s$, as required for the [linear bound](AbcParcelEntries.lean).

This cutoff eventually exceeds every one of the earlier fixed power cutoffs. For every fixed $m$, a [single threshold](AbcParcelLimit.lean#L20) gives

$$s^m<J^{m+1}$$

at every larger $s$. The threshold is independent of the exponent $k$ used in the label test. Indeed, the [distinct-prime estimate](DISTINCT.md) applied with base $F^{2(m+1)}$ gives $H^{2(m+1)}\le A\operatorname{rad}(s)\le As$. Above $2^{2(m+1)}A$ we have [$(2H)^{m+1}<s$](AbcParcelPrice.lean). Thus $J\ge1$ and $s=HJ+v<2HJ$. Raising to $m+1$ and cancelling $s$ gives [the strict improvement](AbcParcelCut.lean). This argument keeps $m$ fixed throughout.

## Which exponent can carry a large label?

If an entry satisfies $j^{k+1}>s^k$, the strict lower label comparison gives

$$
(jc)^k>j^{k+1}s^k>s^{2k}.
$$

Thus $jc>s^2$, and multiplying by $s^k$ gives $c^{k+1}>s^{k+2}$. In short, [the upper comparison](AbcParcelPass.lean) holds at $k$ and fails one step later. Since $c>s$, it [fails at every later exponent](AbcParcelLast.lean). Consequently a pair of summand rows can contribute to [the last count in the table](AbcParcelUnique.lean) at most once. This is where the same $H$ applies simultaneously across all exponents.

An [internal example](AbcParcelExample.lean) is $1+8=9$, $s=6$, $k=4$ and $j=5$. It satisfies $5\cdot6^4<9^4\le6^5$ and $6^4<5^5$. At this support $J=0$ and the first omitted label also occurs. This verifies that the remaining test has actual instances.

### A quantitative test at the next exponent

Let $r=\operatorname{rad}(abc)$. If $j=J+1$ occurs and $c^{k+1}\le A r^{k+2}$ for a positive count $A$, then [the same comparison with the width retained](AbcLiftStop.lean) gives $s<(HA)^{k+1}$. For each fixed $A$ the right side is eventually smaller than $s$. Thus at sufficiently large occurrences of this label even the estimate with coefficient $A$ fails at the next exponent. [The odd-power comparison](ODD-LIFT.md) applies this conclusion to all simultaneous high odd powers and identifies a necessary repeated prime in each representation.

## The open implication

For each fixed positive $k$, must there be a threshold above which no permitted sum satisfies

$$
(J+1)s^k<c^k\le s^{k+1}\ ?
$$

[This one-label test](AbcParcelFront.lean#L21) uses the quotient computed at the same $s$. If the label $J+1$ is absent, every larger label is absent by monotonicity. The unconditional linear bound then includes the entire listing. [The previous descent](AbcSmoothBackward.lean) converts a threshold $T$ for this statement into the common coefficient $(T+2(k+1))^{k+1}$.

Conversely, above the cutoff threshold at $m=k$, label $J+1$ forces the next exponent to fail. Since $\operatorname{rad}(abc)\le s<c$, the same failure holds at the actual radical. Ordinary abc would bound the heights of these failures by its [tail implication](AbcTail.lean). This proves [equivalence](AbcParcelReturn.lean#L78). The uniform count of possible pairs leaves the absence of even one such pair unresolved. A counterexample needs the locked datum, one fixed positive $k$ and occurrences of the indicated label at arbitrarily large $s$.

[The general proof](AbcReturn.lean#L33) derives these results before recording them. [The closed instance](AbcModel.lean#L18) uses the inherited model. See the [package audit](README.md#verification) for the checks and the remaining foundation dependencies.
