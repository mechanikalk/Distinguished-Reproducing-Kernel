# How the divisor sum forces four distinct primes and a fourth power

[Jump to the fourth prime](#four-distinct-primes) · [Prime fourth power](#a-prime-fourth-power) · [Recovering a power](#recovering-a-missing-full-power) · [Power bound](#three-times-the-square) · [Prime bound](#why-every-prime-cube-is-smaller-than-the-sum) · [Public theorem](OPReturn.lean#L1722) · [Input and checks](README.md#input-and-checks)

Start with the [divisor scan](../number-theory/CountDivisorRead.lean#L106) and its [two distinct primes](OPFactors.lean#L19). The [third-prime theorem](OPChains.lean#L100) forces a further prime outside any such pair whenever the endpoint is odd and perfect. This argument applies to arbitrary counts, including those outside the unit column. It does not require a formula for the sum of divisors.

For two distinct prime norms $p,q$, the [two opposite paths](README.md#reading-a-divisor-sum-from-two-paths) give an independent way to measure the scan at $pq$ and $p^2q$. The sum of their scaled outputs equals the divisor sum plus the trace. The argument below also covers counts without these factorizations.

Fix the positive endpoint $n$. Let $D$ be the positive divisor rows visited by the scan and $S$ their sum. The order of visits and the [bound on a divisor](../number-theory/CountDivisorRead.lean#L111) ensure one hit per row. For each prime $p$, draw an edge from $d$ to $pd$ whenever both are hits. Every edge goes to a strictly larger count and two different starts cannot have the same target, by cancellation.

## Count a target once

Choose two distinct odd prime divisors. The [remainder of each on division by two](OPPrimeOrder.lean#L18) is one, and its quotient is positive. That gives a lower bound of three. If the quotient is greater than one, the lower bound rises to five. Since the divisors are distinct we can [label them](OPPrimeOrder.lean#L44) so $p\ge 3$ and $q\ge 5$. Make two passes over the same hits.

1. Retain the rows $d$ for which $pd$ does not divide $n$. Call their sum $A$. Multiplying every removed row by $p$ gives distinct rows in $D$ of total weight $p(S-A)$. The unit cannot be a target. In particular $3(S-A)\le S$ and $3A\ge 2S$.
2. Among those retained, keep just the rows $d$ for which $qd$ does not divide $n$. Call their sum $B$. Every target $qd$ of this second pass was retained by the first. Otherwise $pqd\mid n$ gives $pd\mid n$ by [transitivity](../number-theory/CountDivisibility.lean#L46), contradicting the first pass at $d$. The targets are again distinct. So $5(A-B)\le A$ and $5B\ge 4A$.

The second pass uses the [commutative square](OPChains.lean#L41) $d,pd,qd,pqd$. A shared target is counted once within the pass where it is needed. The proof never adds the two sets of targets together. Reversing the passes keeps exactly the same final rows. Repetitions of a prime simply give longer chains.

Together these inequalities give $15B\ge 8S$. If $S=2n$ then $15B\ge16n$, so $B>n$. The endpoint $n$ itself survives both passes. A further positive hit $d<n$ must survive. Write $n=dc$. Its cofactor $c$ is positive and different from one. Take [a prime divisor](../number-theory/CountPrimes.lean#L103) $r$ of $c$. Then $rd\mid n$. The two failed edge tests at $d$ show $r\ne p,q$. This forces a third distinct prime.

For example, at $n=45$ and $(p,q)=(3,5)$, the first pass leaves $9,45$ and the second leaves $45$. The readings are $S=78$, $A=54$, $B=45$. With an extra factor 7 at $n=315$, the final rows are $45,315$. A third prime is necessary but does not force perfection. The oddness assumption matters at $n=28$, where the smaller prime is two and the first estimate with three fails.

## How the scans are compared in Lean

[Partition](OPPartition.lean#L18) splits the two running totals at each hit. For either pass, the [prefix comparison](OPTransport.lean#L20) finds the scan just before the target $pd$ and bounds its sum plus $pd$ by the final sum. The [transport proof](OPTransport.lean#L52) inducts over removed hits. All the preceding targets fit before $pd$ because the multiplier is positive. A miss preserves the running sum. This proves the needed inequality without constructing an external set of divisors.

[The arithmetic proof](OPExcess.lean#L39) avoids subtraction. Write $S=u+A$ and $A=v+B$, with $u,v$ the removed sums. Cancelling the common summands gives $2u\le A$ and $4v\le B$. If $B\le n$, then $n\le u+v$ and $u\le 2v$, so $4v\le n\le3v$. That forces $v=n=0$, contradicting positivity. The [remaining hit](OPTransport.lean#L92) and [its cofactor](OPChains.lean#L53) finish the [two passes](OPChains.lean#L72). The [finite tests](test_examples.py) check target inclusion, order, distinctness and reversal independently of the Lean proof.

The third prime still leaves the odd perfect number problem open. With the three smallest odd primes the analogous inequality gives $105B\ge48S$, which at $S=2n$ only implies $105B\ge96n$. The same estimate alone no longer forces a proper survivor. A stronger constraint would have to use additional information about those chains.

## Exact sums along a repeated prime

[Remove the full power](OPStrip.lean#L18) of a prime $p$ from $n$. Write $n=p^k m$ with $p\nmid m$. The same divisor rows split in two ways.

* The rows without an incoming edge are [exactly the divisors of $m$](OPSweep.lean#L40). Their sum is $\sigma(m)$.
* For $k>0$, the rows with an incoming edge are [exactly $p$ times the divisors of $n/p$](OPSweep.lean#L59). Every source has a target and each target has a unique source. Applying the prefix comparison in [both directions](OPReverse.lean#L19) gives equality of the sums.

Adding the two readings gives [the recurrence](OPChainProduct.lean#L18)

$$
\sigma(p^k m)=\sigma(m)+p\,\sigma(p^{k-1}m)\qquad(k>0).
$$

For $m=1$ the first term is one. Thus $p$ never divides $\sigma(p^k)$, including at $k=0$. Comparing the two recurrences by [induction on the power](OPChainProduct.lean#L31) gives $\sigma(n)=\sigma(p^k)\sigma(m)$. Removing the full power matters. For $12=2\cdot6$ the product of the two readings is $3\cdot12=36$, whereas $12=4\cdot3$ gives the correct sum $7\cdot4=28$.

If the sum is $n+n$, then $p^k$ divides it. The first reading has zero multiplicity at $p$, so [the entire power must divide the second reading](OPChainProduct.lean#L70) by [addition of the multiplicities](OPPowerCancel.lean#L18). For $28=4\cdot7$, the power $4$ divides $\sigma(7)=8$ and $7$ divides $\sigma(4)=7$.

## Exactly one factor of two

For **any positive odd endpoint** the scan gives a characterization.

$$
2\mid\sigma(n),\quad 4\nmid\sigma(n)
\quad\Longleftrightarrow\quad
n=p^k y^2,\quad p\ \text{prime},\quad p\nmid y,\quad p\equiv k\equiv1\pmod4.
$$

This separates the shape forced by the factor of two from the stronger requirement of perfection. The proof starts with the same divisor sums, including at $n=1$.

1. For an odd prime $p$, [each step](OPPowerResidue.lean#L18) adds one to the remainder modulo two. Thus $\sigma(p^k)$ [is even exactly when $k$ is odd](OPPowerResidue.lean#L44). When $p\equiv1\pmod4$ the same argument applies modulo four.
2. If the total is even, [remove a full power](OPSource.lean#L18) of a prime divisor. If its own sum is odd, the complementary sum is even. [Descent](OPSource.lean#L31) finds a contributing prime in that strictly smaller count. Its multiplicity is unchanged when the removed power of a different prime is restored. [Conversely](OPSquareRead.lean#L18) any odd multiplicity contributes a factor of two.
3. It follows that [the divisor sum of an odd endpoint is odd exactly for a square](OPSquareRead.lean#L33). The [root construction](OPAllPairs.lean#L19) uses the paired factor removal already available for multiplicities in a specified class. Every count has remainder zero modulo the unit, so this time it tests every prime. Each removed pair contributes one factor to the root.
4. If the total contains just one factor of two, [halve the contributing sum](OPHalf.lean#L18). The half and the complementary sum are both odd. Thus the complement $m$ is a square and [every other prime has even multiplicity](OPSpecial.lean#L18). This forces the choice of $p$ up to equality of rows. The power is maximal, so $p\nmid m$.
5. If $p\equiv3\pmod4$, the recurrence alternates between one and zero modulo four. Its [even reading](OPMinusPower.lean#L18) would make the total divisible by four. Hence $p\equiv1\pmod4$. Now $\sigma(p^k)\equiv k+1\pmod4$. Since the successor has just one factor of two, [its predecessor](OPClasses.lean#L27) satisfies $k\equiv1\pmod4$.

The [forward proof](OPSpecial.lean#L36) also constructs a root of $-1$ modulo $p$ from its prime class. In the [reverse proof](OPCharacter.lean#L19), the power sum is two modulo four and the square complement has odd sum. Their product is again two modulo four. These two proofs use no perfection premise. For instance $45=5\cdot3^2$ gives $\sigma(45)=78$.

## The same multiplier in both equations

At an odd perfect endpoint the [factorization](OPCharacter.lean#L62) above is forced because $2n$ contains exactly one factor of two. Put $a=p^k$, $m=y^2$ and $\sigma(a)=2r$. For **any** full prime power with even sum the [exact test](OPExchange.lean#L19) is

$$
\sigma(n)=2n \quad\Longleftrightarrow\quad
\exists v,\qquad \sigma(m)=av,\qquad m=rv.
$$

In the forward direction $a$ must divide $\sigma(m)$, as shown above. This gives $v$. Substitute into $\sigma(n)=2r\sigma(m)=2am$ and [cancel the common factors](OPHalf.lean#L39). Conversely the same equations multiply back to $2n$. The quotient $v$ is fixed by the first equation because $a>0$.

| $n$ | $a$ | $m$ | $r$ | $\sigma(m)/a$ | $m/r$ |
|---|---:|---:|---:|---:|---:|
| 28 | 7 | 4 | 4 | 1 | 1 |
| 45 | 5 | 9 | 3 | $13/5$ | 3 |
| 117 | 13 | 9 | 7 | 1 | $9/7$ |
| 5733 | 13 | 441 | 7 | 57 | 63 |

The [examples](test_examples.py) distinguish the two separate divisibilities from agreement. At $5733=13\cdot21^2$, both quotients are integral. They disagree, and indeed $\sigma(5733)=10374$ while $2n=11466$. At $28$, the same multiplier works. This verifies that the test has a positive example when oddness is dropped.

## A bound on every prime divisor

For an odd perfect count $n=pm$ with $p$ prime, [the bound](OPPrimeLimit.lean#L38) is $p\le m$, with strict inequality if $p\nmid m$. If $p\mid m$ the bound is immediate. Otherwise $p$ occurs exactly once and $2r=p+1$. The multiplier equations give $m=rv$ and $\sigma(m)=pv$.

The [two other primes](OPPrimeLimit.lean#L18) must both divide $m$. Its [divisor sum cannot be prime](OPNonprimeSum.lean#L32), since splitting off one full power leaves two sums greater than one. In particular $v$ cannot be one. Consequently $m\ge 2r=p+1$. At the even perfect count $28$, the prime $7$ exceeds its cofactor $4$ and $\sigma(4)=7$. This is precisely the step where the odd case uses the third prime.

## Which power contributes a given prime?

Given a reading of $n>0$ and a prime $q$ dividing $\sigma(n)$, [descend through the full prime powers](OPDonor.lean#L18). At $n=p^k m$ with $p\nmid m$, $q$ divides $\sigma(p^k)$ or $\sigma(m)$. In the second case descend to $m$. Restoring $p^k$ leaves the contributing prime's multiplicity unchanged. Thus some $p\ne q$ dividing $n$ contributes $q$ through its actual full power. The [converse](OPDonor.lean#L55) holds for every such power.

At a [perfect endpoint](OPIncoming.lean#L19), an odd prime $q$ divides $n$ exactly when it occurs in one of these sums. There is also an [exact test for the contribution](OPPowerHit.lean#L19). The [power recurrence](OPGeometric.lean#L18) gives

$$
(p-1)\sigma(p^k)+1=p^{k+1}.
$$

When $p\not\equiv1\pmod q$, the test is $p^{k+1}\equiv1\pmod q$. When $p\equiv1\pmod q$, the power returns to one at every step and the test becomes $q\mid k+1$. For example, $7^2\equiv1\pmod3$ while $\sigma(7)=8$ misses $3$. The next sum $\sigma(7^2)=57$ hits it.

If $k$ is even and $q$ occurs, the same return exhibits [a square root of $p$ modulo $q$](OPPowerHit.lean#L54).

$$
(p^{k/2+1})^2\equiv p\pmod q.
$$

Take $q$ to be the [unique prime of odd multiplicity](OPIncoming.lean#L42) in an odd perfect candidate. At least one other prime must contribute $q$. Every contributing prime must be a square modulo $q$, since all their exponents are even. For instance $13\mid\sigma(3^2)$ and $9^2\equiv3\pmod{13}$. The contribution disappears at $\sigma(3^3)=40$, so testing a shorter power could give a false hit.

## When a prime of the norm cannot contribute

Suppose $p$ is prime and an odd prime $q$ divides the unit-column norm $p^2+1$. The [divisor sum has an exact test](OPTurnHit.lean#L28).

$$
q\mid\sigma(p^k)\quad\Longleftrightarrow\quad4\mid k+1.
$$

For the forward implication, $p^{k+1}$ returns to one modulo $q$. The powers of $p^2$ [alternate between minus one and one](OPNegate.lean). Squaring the return shows that $k+1$ is even. [Reading the original return at half this exponent](OPDoubleOrder.lean) shows the half is even too. For the converse, $p^4$ returns to one, and $p\equiv1\pmod q$ would give $q\mid2$.

For odd $p$, this hit [forces $4\mid\sigma(p^k)$](OPTurnHit.lean#L66). The sum is even because $k$ is odd. If it contained only one factor of two, the [prime class test](OPClasses.lean#L56) would put $p$ in the unit class modulo four, giving $\sigma(p^k)\equiv k+1\equiv0\pmod4$ again. At $p=3$ and $q=5$, the sum $40$ at exponent three shows the hit. At $p=2$ and $q=5$, the sum $15$ shows why forcing four in the sum needs odd $p$.

Consequently, if an odd perfect candidate contains $p$ and $q$ with $q\mid p^2+1$, write $n=p^k q^j y$ with both powers maximal. [Removing both powers](OPBothRemoved.lean#L19) leaves the requirement

$$
q^j\mid\sigma(y).
$$

Indeed $q$ misses $\sigma(p^k)$ because $4$ cannot divide $2n$. It always misses $\sigma(q^j)$. Cancelling those two readings preserves the entire required power. For $3^2\cdot5\cdot7^2$ the pair $(3,5)$ already fails since $5\nmid57$. Replacing $7^2$ with $11^4$ passes that pair because $5\mid16105$, yet the total sum is still different from $2n$.

## Removing a group of prime powers

Take a coprime split $n=ab$. The [product proof](OPCoprimeProduct.lean#L19) removes the whole power of one prime from $a$ at each step. This prime misses $b$, so the same power comes out of the scan at $ab$. The proof ends with the reading at one. Hence $\sigma(ab)=\sigma(a)\sigma(b)$.

At a perfect endpoint, let $q$ be any odd prime of multiplicity $j$ in $n$. Doubling leaves that multiplicity unchanged. The [exact comparison](OPBalance.lean#L36) is

$$
q^j\mid\sigma(b)\quad\Longleftrightarrow\quad q\nmid\sigma(a).
$$

If both $q^j\mid\sigma(b)$ and $q\mid\sigma(a)$ held, the product would contain an extra copy. In reverse, the cancellation result passes the required power across a factor missed by $q$.

For an odd perfect candidate, [one sufficient test](OPRemoveGroup.lean#L19) for removing all of $a$ checks each full $p^k$ in $a$. Any one of the following suffices for that prime, and different primes may pass different tests.

- $p=q$.
- $q\mid p^2+1$.
- $q\mid p+1$ and $k$ is even.
- $p\equiv1\pmod q$ and $q\nmid k+1$.

The third test uses the [two-step return](OPMinusHit.lean#L17). When $q\mid p+1$, the exact hit condition is $2\mid k+1$. In particular, a hit at such a full power in an odd perfect number [identifies the exceptional prime](OPMinusHit.lean#L44). If $q$ divided the sum of $a$, [the earlier descent](OPDonor.lean) would locate a full prime power in $a$ contributing it. Each of the four tests precludes that contribution. The list gives sufficient exclusions and leaves other residue classes open.

## Four distinct primes

[The result](OPFourPrimes.lean#L20) constructs four pairwise distinct prime divisors of every positive odd endpoint with $\sigma(n)=2n$. It combines the order of the divisor scan with the exceptional prime forced by the single factor of two.

### A third pass

Let $p,q,r$ be primes. [Run three passes](OPThreePasses.lean#L37) on the same divisors. Each removes a surviving row if multiplying by that prime still gives a divisor. Missing an edge persists under the other multiplications. Thus all third-pass targets still belong to the second retained set. Write the successive retained sums as $A,B,G$ and the removed sums as $U,V,Y$. Then

$$
2n=U+A,\qquad A=V+B,\qquad B=Y+G,\qquad
pU\le2n,\quad qV\le A,\quad rY\le B.
$$

If $G>n$, the surviving rows include a proper divisor. Any prime of its quotient into $n$ gives a fourth edge and differs from all three tested primes.

Suppose $p\ge3$, $q\ge m+1$ and $r\ge a+1$. [The first two passes](OPTwoBounds.lean#L49) give $4n\le3A$ and $mA\le(m+1)B$, hence $4mn\le3(m+1)B$. The third gives $aY\le G$. Put $h=m-3>0$. The [two useful choices](OPThreshold.lean#L47) satisfy $4m=ha$.

| Lower bounds for $p,q,r$ | $m$ | $h$ | $a$ |
|---|---:|---:|---:|
| $3,5,17$ | 4 | 1 | 16 |
| $3,7,9$ | 6 | 3 | 8 |

If $G\le n$, then $B\le Y+n$ and $4m=3(m+1)+h$ give

$$
4mY=haY\le hn\le3(m+1)Y.
$$

[Cancellation](OPDeficit.lean#L20) forces $Y=0$ and then $n=0$, a contradiction.

### The exceptional prime

Its class is one modulo four. [Stepping through that class](OPSmallSpecial.lean#L19) leaves five, thirteen and the range starting at seventeen. The unit and the square of three fail the prime test.

- **At least seventeen.** The two other prime divisors can be ordered with lower bounds three and five. The first row of the table applies.
- **Thirteen.** [Seven must divide the endpoint](OPSeven.lean#L59) because it divides $13+1$ and the exponent of thirteen is odd. A third prime is at least three. The second row of the table applies.
- **Five.** Three divides the endpoint since $3\mid5+1$. A prime $p$ contributing five to the divisor sum has even exponent $k$. [Testing all five remainders](OPFive.lean#L18) leaves $p\equiv1\pmod5$ and $5\mid k+1$. [This gives $p>5$ and $k\ge4$](OPFiveSource.lean#L32). The following short sum forces a fourth prime.

### Why the five terms force another prime

For any prime $p$, [division of lengths](OPLength.lean#L40) implies division of sums. If $i+1\mid k+1$, then $\sigma(p^i)\mid\sigma(p^k)$. Indeed the power returns to one at step $i+1$ modulo $(p-1)\sigma(p^i)$. It returns again at step $k+1$. Cancel $p-1$ from the two readings.

For any odd prime $q$ with $p\equiv1\pmod q$, the sum at **length** $q$ [contains exactly one factor of $q$](OPFiveCofactor.lean#L18). The [scan recurrence](OPLengthStep.lean#L19) gives a count $X$ with

$$
\sigma(p^k)=(p-1)X+(k+1),\qquad 2X\equiv k(k+1)\pmod q.
$$

At $k+1=q$ this makes $q\mid X$. The first term contains two copies of $q$, so removing one copy from the sum leaves a unit remainder modulo $q$.

Apply both results to $q=5$. The sum $1+p+p^2+p^3+p^4$ divides $\sigma(p^k)$. It is odd, [misses three and differs from five](OPMissingThree.lean#L18), and misses $p$. Removing its single five leaves a positive nonunit. [Any prime of that cofactor](OPFourthFive.lean#L19) must divide $n$ and differs from $3,5,p$.

For example, $3^2\cdot5\cdot11^4$ passes the earlier pair test. Now $\sigma(11^4)=16105=5\cdot3221$ requires $3221$, absent from that endpoint. This illustrates the forced fourth prime. It does not show that the process must continue indefinitely.

## Nine or a prime fourth power

An odd perfect count must satisfy [at least one of two conditions](OPNineOrFourth.lean#L41).

$$
9\mid n \qquad\text{or}\qquad p^4\mid n\ \text{for some prime }p.
$$

The new information comes from following a contribution **inside the square complement**. Assume that no prime fourth power divides $n$. The exceptional exponent is one because it is $1$ modulo four. Every other positive exponent is two. Write $n=qm$ with $q$ the exceptional prime. The [complementary equations](#the-same-multiplier-in-both-equations) give

$$
\sigma(m)=qv,\qquad m=rv.
$$

If $v=1$, then $\sigma(m)=q$ would be prime, contradicting the [complement bound](OPPrimeLimit.lean#L18). Thus $v$ has a prime factor $z$ [dividing both](OPNineOrFourth.lean#L19) $m$ and $\sigma(m)$. A full power in $m$ must supply $z$ by the [divisor product comparison](OPDonor.lean). That power is $p^2$ for a prime $p\ne z$. Consequently

$$
z\mid 1+p+p^2,\qquad z^2\ \text{is the full power of }z\text{ in }n.
$$

For any input $x$, set $C(x)=x(x+1)+1$. The [descent](OPTripleClass.lean#L37) rules out **every** divisor $g$ of $C(x)$ with $3\mid g+1$. Reduce $x$ below $g$ and compare the two representatives $y$ and $g-1-y$. Their consecutive products agree modulo $g$. Since $g\equiv2\pmod3$, at least one product is divisible by three. With that choice, $C(y)=gv$ has $0<v<g$ and $3\mid v+1$. Repeating at $v$ contradicts descent.

It follows that [a prime factor](OPTripleClass.lean#L66) of $C(p)$ is either three or $1$ modulo three. In the latter case [three divides](OPTripleResidue.lean#L35) $C(z)=\sigma(z^2)$. In either case [three divides the perfect count](OPTripleEdge.lean#L50). It cannot be the exceptional prime because that prime is $1$ modulo four. Its positive even exponent supplies nine.

The exact equation is essential. The number $5(7\cdot11\cdot13)^2$ has four prime factors and the required exceptional shape. Even the contribution $7\mid\sigma(11^2)$ occurs. But $3\mid\sigma(7^2)$ and $3\nmid n$, so the second contribution cannot return. This gives the disjunction. The next argument removes the first alternative as a way to avoid the second.

## A prime fourth power

Every odd perfect count has a prime $p$ with $p^4\mid n$. The [proof](OPFourth.lean#L19) first [searches through the endpoint](OPPowerSearch.lean#L19) for a prime power witness. Here is how the two copies of three rule out failure of that search.

Suppose no prime fourth power divides $n$. The [multiplicities](OPShortPowers.lean#L29) are one at the exceptional prime $Q$ and two at every other prime of $n$, including three by the preceding argument. Since $Q$ cannot divide $Q+1$, a squared prime must supply $Q$. The class restriction on $C(p)$ gives $Q\equiv1\pmod3$ since $Q\ne3$. Thus $3\nmid Q+1$.

### Counting repeated contributions

Say that a prime $p$ [supplies](OPSupply.lean#L17) a count $z$ if $z$ divides the divisor sum of the full power of $p$ in $n$. Removing that power leaves the multiplicities of every other prime unchanged. The [pair](OPSupply.lean#L60) and [triple](OPSupply.lean#L72) comparisons therefore multiply contributions from distinct primes. The supplied counts can coincide. For example, $3\mid\sigma(7^2)$ alone gives no second three, whereas $3\mid\sigma(7^2)$ and $3\mid\sigma(13^2)$ give $9\mid\sigma(7^2\cdot13^2)$.

A squared prime $A$ supplies three exactly when $A\equiv1\pmod3$. It then supplies exactly one copy by the [length comparison](OPFiveCofactor.lean#L18). The [second contributor proof](OPSecondContributor.lean#L18) removes $A^2$ from $n$. Because $9\mid\sigma(n)$, the complementary sum must still contain three. Recover a full prime power supplying it there, then restore $A^2$. This gives a different squared prime $B\equiv1\pmod3$. A [third such prime](OPExactlyTwo.lean#L34) would force $27\mid\sigma(n)$, impossible because [doubling preserves the multiplicity of an odd prime](OPBalance.lean#L17).

### Forcing the last factor

The [row computations](OPRowValues.lean#L19) and [prime tests](OPLowValues.lean#L19) give $C(3)=13$. If $Q=13$, then $Q+1=14$ forces seven, so take $A=7$. Otherwise take $A=13$. Either way $A\le13$, and one factor outside $C(B)$ already supplies $A$.

Put $\beta=C(B)/3$. The [possible primes in this quotient](OPThirdOutput.lean#L40) are $A$ and $Q$. Indeed three has been removed, $B$ misses its own reading, and any other prime in the quotient must have class one and divide $n$. The [multiplicity limits](OPThirdBounds.lean#L19) allow at most one copy of each. A second $A$ here would combine with the earlier copy to give three in total, while $Q$ has multiplicity one throughout $\sigma(n)$. Since $B\ge7$, [the quotient exceeds thirteen](OPLargeThird.lean#L19). This [forces $Q\mid\beta$](OPForcedSource.lean#L19).

- [If $Q=13$](OPExtraSeven.lean#L35), then $C(3)$ already supplies the only allowed copy of $Q$.
- [If $A=13$](OPShortFinal.lean#L46), then $C(13)=3\cdot61$. The prime $61$ cannot be $Q$ since $C(B)$ already supplies $Q$. Hence [it must be $B$](OPShortFinal.lean#L20). Now $C(61)=3\cdot13\cdot97$, so the remaining factor after removing three and $A$ is $Q=97$. But $Q+1=98$ forces seven, a third squared prime of class one.

The last case illustrates the constraint. Take $n=3^2\cdot13^2\cdot61^2\cdot97$. The two threes balance, but seven is missing. Adjoining $7^2$ supplies the missing power and gives the forbidden third three. The [example checks](test_examples.py) test both failures independently. The proof rules out every odd perfect endpoint without a prime fourth power. It leaves endpoints with higher multiplicities open.

## Recovering a missing full power

The [complementary equations](#the-same-multiplier-in-both-equations) began with a choice of prime and exponent. We can reverse the question. Start from **any positive count** $m$, read its own divisors and form

$$
u=\sigma(m),\qquad z=2m,\qquad v=\gcd(z,u),\qquad a=u/v.
$$

The [construction](OPReduced.lean#L19) gives $v,a$ and the candidate endpoint $am$. All three are unique by rows. No perfect endpoint is needed for this construction. If $u\le z$, write $D=z-u$ for the deficiency of $m$.

### The exact comparison

Suppose $A=p^k$ is a proposed full power, $p$ prime and $p\nmid 2m$. Then the [completion theorem](OPCompletion.lean#L19) gives

$$
\sigma(Am)=2Am
\quad\Longleftrightarrow\quad
A=a,\quad u\le z,\quad pD+v=z.
$$

Here is how the same multiplier is fixed. Write $B=\sigma(A)$. From $Bu=Az$ and $p\nmid B$ the whole power $A$ divides $u$. Write $u=Av'$ and cancel to get $z=Bv'$. Since $p\nmid z$, no prime in $A$ divides $z$. Thus [the entire gcd](OPRatioGCD.lean#L18) of $z,u$ is $v'$. This uses the same [gcd argument](OPFirstGCD.lean#L18) that removes a coprime cofactor at a first shared norm. For the exceptional prime, $m$ is a square and $u$ is odd, so this gcd also equals $\gcd(m,u)$.

The last divisor hit gives $B\ge A$. Its excess over $A$, multiplied by $v$, is exactly $D$. Scale the existing geometric identity $(p-1)B+1=pA$ by $v$. It gives $(p-1)z+v=pu$, or [the gap equation](OPRatioGap.lean#L18) $pD+v=z$. In the [reverse proof](OPRatioTest.lean#L18), the equation gives $(p-1)z+v=pu=(p-1)Bv+v$. Cancel the common summand and the nonzero predecessor of $p$ to recover $z=Bv$. Multiplication now gives perfection.

When $k>0$, $D$ is positive. Otherwise $u=z=v$ would force $A=1$. Thus a possible prime is fixed by $p=(z-v)/D$. The [exponent test](OPGapExponent.lean#L19) also gives $D\mid z$ exactly when $k=1$. Indeed $v\mid D$, and if $D\mid z$ then $D\mid v$ by the gap equation. Hence $D=v$ and $A=p$. Conversely, $\sigma(p)=p+1$ gives $D=v$ immediately. At $k=0$ the endpoint stays at $m$, so perfection gives $D=0$. Then $D\nmid z$ because $z>0$.

### A test using only the smaller scan

The [existence equivalence](OPOddTest.lean#L19) leaves one question. Does any positive odd $m$ satisfy all three conditions below?

1. $u\le z$.
2. A prime fourth power divides $a$.
3. Every prime $q$ dividing $a$ misses $z$ and satisfies $qD+v=z$.

For [necessity](OPReduceOdd.lean#L18), remove the **full** power of a prime supplied by the [fourth power theorem](#a-prime-fourth-power). This gives a strictly smaller odd $m$ and leaves the fourth power in $a$, even if the exponent exceeds four. For [sufficiency](OPRebuild.lean#L19), use any prime of $a$. The fourth power guarantees one exists. Its equation gives $D>0$. Cancelling the common gap in every other equation [forces a single prime](OPSingleBase.lean#L17). Removing its full power leaves one, since a nonunit remainder would have a different prime. The exclusion at $2m$ makes $am$ odd and the reverse comparison proves it perfect. This direction needs only a nonunit numerator.

| $m$ | $u$ | $v$ | $a$ | $D$ | What the comparison detects |
|---:|---:|---:|---:|---:|---|
| 4 | 7 | 1 | 7 | 1 | The power seven completes the even perfect endpoint $28$. |
| 31 | 32 | 2 | $2^4$ | 30 | Two solves the gap equation but divides $2m$. The endpoint $496$ is even. |
| 45 | 78 | 6 | 13 | 12 | The gap selects seven, which differs from the prime in $a$. |
| 809 | 810 | 2 | $3^4\cdot5$ | 808 | Two distinct primes cannot both satisfy the same positive gap. |
| 1249 | 1250 | 2 | $5^4$ | 1248 | A pure fourth power misses $2m$ but fails the gap equation. |

These [independent checks](test_examples.py) separate the restrictions. The proof supplies a test for each smaller count. The existence of a passing odd count remains open.

## Why the common multiplier exceeds one

Suppose $n=Am$ is odd and perfect with $A=p^k$ and $p\nmid m$. The [two scans](#the-same-multiplier-in-both-equations) give $\sigma(m)=Av$ and $2m=\sigma(A)v$. Can $v=1$? This would give simultaneous equations

$$
\sigma(m)=p^k,\qquad \sigma(p^k)=2m.
$$

The [case split](OPPureScan.lean#L57) excludes $k=0$ using the unit scan and $k=1$ using the [prime case](OPPrimeLimit.lean#L18). For $k\ge2$, the first sum is odd, so $m$ is a square. The second sum has exactly one factor of two, so $p\equiv1\pmod4$ and $p\ge5$.

### How each full power constrains the same length

Take any full power $r^h$ in $m$, so $h\ge2$. Put $W=\sigma(r^h)$ and $L=k+1$. The [local scan](OPLocalReturn.lean#L97) gives two pieces of information about $W$.

1. It divides $\sigma(m)=p^k$, so $W$ is itself a power of $p$. Also $p^L=1+(p-1)\sigma(p^k)=1+2(p-1)m$. Hence $W^L\equiv1\pmod{r^h}$.
2. It has the form $W=1+ru$ where $u=\sigma(r^{h-1})$ and $r\nmid u$.

The [return proof](OPReturnOrder.lean#L19) works directly with the count steps. Let $x=1+y$ with $y=tu$, where $r$ is an odd prime, $r\mid t$, $t>0$ and $r\nmid u$. At step $n$ the [three readings](OPReturnTriangle.lean#L44) satisfy

$$
x^n=1+ys,\qquad s=n+yg,\qquad 2g+n\equiv n^2\pmod r.
$$

Incrementing $n$ adds $s$ to $g$ and $x^n$ to $s$. At $n=r$ the last relation forces $r\mid g$, so $s=r(1+y(g/r))$. This gives $x^r=1+tr u'$ with $r\nmid u'$. If $x^n$ returns to one modulo $tr^a$ with $a>0$, cancellation gives $r\mid s$ and thus $r\mid n$. Replace $x,t,n$ by $x^r,tr,n/r$ and repeat. The modulus stays fixed. This proves $r^a\mid n$.

[Conversely](OPReturnExact.lean#L61), raising a reading $1+g$ to $r$ multiplies its gap by $r+gG$ for a count $G$. When $r\mid g$, this gains at least one factor of $r$. Starting at $g=tu$ gives the return at $r^a$, and it persists at every multiple. This direction uses neither oddness nor $r\nmid u$. Together the directions give [the exact set of return lengths](OPReturnExact.lean#L77).

Apply this with $x=W$, $t=r$, $a=h-1$, $n=L$. Every $r^{h-1}$ divides $L$. In particular $r$ also divides $L$, so $r^h\mid L^2$. The [multiplicity comparison](OPAssemble.lean#L63) assembles the full powers at the same target, giving [the bound](OPSquareLength.lean#L35) $m\mid(k+1)^2$.

But the last divisor hit contributes $p^k$ and [power growth](OPPowerGrowth.lean#L56) gives

$$
2m=\sigma(p^k)\ge p^k>2(k+1)^2\ge 2m.
$$

The strict step starts at $25>18$. This [rules out the simultaneous equations](OPPureScan.lean#L19) for $k\ge2$. Oddness matters in the length argument. For $m=16$, $p=31$, $k=1$ both equations hold and $16\nmid4$.

### Every prime power lies below the square root

The multiplier now has [a prime divisor](OPPowerLimit.lean#L54). For $k>0$ the deficiency is positive, hence $2A\le Av=\sigma(m)<2m$. This proves [the strict comparison](OPPowerLimit.lean#L19) $A<m$. A smaller power of the same prime divides the full power, so [every prime power](OPPowerHistory.lean#L19) $Q\mid n$ satisfies $Q^2<n$.

At a perfect $N(x)=x^2+1$ with even $x$, this implies $Q\le x$. There must be [one earlier even input](OPPowerHistory.lean#L45) $y<Q$ with $Q\mid N(y)$. The cube $18+i$ illustrates the extra constraint. The primes $5$ and $13$ occur at $2$ and $8$, but $25$ first occurs at $18$. Conversely $N(132)=5^2\cdot17\cdot41$ meets the power bound and still fails perfection. The [finite checks](test_examples.py) separate these conditions.

## Why the common multiplier reaches three

Can $v=2$? Substitution into $\sigma(m)=Av$ and $2m=\sigma(A)v$ would give

$$
\sigma(m)=2p^k,\qquad m=\sigma(p^k).
$$

For $k=0$ the second equation gives $m=1$ and the first fails. For $k>0$, $p$ is odd and the second sum is odd. Thus $k$ is even and at least two. Write $L=k+1$ again.

### Which factor supplies the two?

Apply the [single factor of two](#exactly-one-factor-of-two) to $m$. It gives $m=s^j R$ where $R$ is a square, $s\nmid R$, $s$ is prime and $s\equiv j\equiv1\pmod4$. Since $\sigma(s^j)$ divides $2p^k$, [the exponent must be one](OPDoubleSpecial.lean#L19).

Indeed, write $j+1=2b$ with $b$ odd. The geometric identity gives

$$
\sigma(s^j)=\sigma(s^{b-1})(s^b+1).
$$

For $b>1$ the first factor is odd and exceeds one. The second is even and exceeds two. Both must contain $p$. The first then forces $s^b\equiv1\pmod p$ and the second forces $s^b\equiv-1\pmod p$, impossible at an odd prime.

[Splitting the sum](OPDoubleSplit.lean#L18) now gives $m=sR$, $s+1=2p^i$ with $i>0$, and $\sigma(R)\mid p^k$. Write $R=y^2$. Since $m=\sigma(p^k)\equiv1\pmod p$ and $s\equiv-1\pmod p$, [the same $y$ gives a turn](OPDoubleTurn.lean#L18) at $p$. In particular $p\equiv1\pmod4$ and $p\ge5$.

### Two bounds at one length

The [square argument](OPSquareLength.lean#L18) needs only the two divisibilities $\sigma(R)\mid p^k$ and $R\mid\sigma(p^k)$. They give $R\mid L^2$ exactly as before. For example, both hold at $R=9$, $p=13$, $k=8$.

The remaining factor $s$ divides $\sigma(p^k)$, so $p^L\equiv1\pmod s$. Raise $2p^i=s+1$ to the same length $L$. This gives $2^L\equiv1\pmod s$. Write $2^L=1+sw$. Since $s\equiv1\pmod4$ and $4\mid 2^L$, the count $w$ is three modulo four. Thus [the other bound](OPDoublePeriod.lean#L62) is $3s<2^L$. For instance $p=37$, $s=73$ and $k=8$ give $2^9=1+7\cdot73$. The examples exercise each bound separately.

Putting both bounds on the same $m$ gives [the contradiction](OPDoubleScan.lean#L18)

$$
3p^k\le3m=3sR<2^L L^2<3p^k.
$$

The [last comparison](OPDoubleGrowth.lean#L107) starts at $2^3\cdot3^2=72<75=3\cdot5^2$. The left side grows by at most four at each step because $(L+1)^2\le2L^2$ for $L\ge3$. The right side grows by at least five.

### A stronger bound for every power

The [two exclusions](OPThreeFull.lean#L17) give $v\ge3$. Hence for any full power $A=p^k$ with $k>0$,

$$
3A\le\sigma(m)<2m.
$$

Multiplying by $A$ and comparing smaller powers with $A$ gives [the first improvement](OPThreePowers.lean#L17)

$$
Q\mid n,\quad Q=p^h,\quad h>0\quad\Longrightarrow\quad 3Q^2<2n.
$$

For example $N(882)=5^2\cdot29^2\cdot37$ passes the earlier square bound. But $3\cdot29^4>2N(882)$. Oddness is essential. At the even perfect endpoint $28=4\cdot7$ the complementary scan gives $\sigma(7)=8=2\cdot4$. The new bound is necessary, and the [smaller scan](#a-test-using-only-the-smaller-scan) still asks for a passing odd count.

## Why the common multiplier reaches five

Fix any full power $A=p^k$ in an odd perfect candidate $n=Am$, with $p\nmid m$. Write $B=\sigma(A)$. The [common multiplier](#the-same-multiplier-in-both-equations) satisfies both $\sigma(m)=Av$ and $2m=Bv$. The exclusion of three uses both equations at this same $m$. For example, $m=9$ and $A=5$ give $2m=3B$ but $\sigma(m)=13\ne15$.

### The prime power supplying three

Suppose $v=3$. The case $k=0$ would give $2m=3$, so $k>0$ and $p$ is odd. Then $3\mid m$ and $p\ne3$. Since $\sigma(m)=3A$ is odd, $m$ is a square. The [split](OPThreeSplit.lean#L18) chooses a full prime power $q^j$ of $m$ with

$$
3\mid\sigma(q^j)\mid 3p^k.
$$

Here $j$ is even. Reducing the repeated sum modulo three [forces](OPDonorThreeLength.lean#L49) $q\equiv1\pmod3$ and $j+1=3u$. In particular $T=1+q+q^2$ divides the longer sum. As $3\mid T$ and $T>3$, the only possible form is $T=3p^i$ with $i>0$. Also $p\nmid q-1$, since otherwise $T\equiv3\pmod p$.

The quotient $\sigma(q^j)/T$ must be a power $p^a$. Now $q^3=1+(q-1)T$, and raising this equation to $u$ gives $q^{3u}=1+(q-1)T p^a$. The [exact return argument](OPDonorThreeBound.lean#L53) forces $p^a\mid u$. But the same quotient is $1+q^3+\cdots+q^{3(u-1)}$, strictly larger than $u$ for $u>1$. Hence [the exponent is two](OPDonorThree.lean#L21). For instance $\sigma(13^2)=3\cdot61$. At exponent eight, three still divides the sum but $3^2$ divides it too.

### Comparing both factors of the square

Write $m=q^2R$ with $R$ square and $\sigma(R)\mid p^k$. Put $L=k+1$. The factor $p$ of $T$ is one modulo three. The equation $3B=2m$ gives exactly one factor of two in $B$, hence $p\equiv1\pmod4$ and $L$ is even. Also $9\mid m$, so $3\mid B$ and therefore $3\mid L$. These [constraints together](OPThreeSize.lean#L19) give $p\ge13$ and $k\ge5$.

- Since $q\ne3$, the equation $3B=2m$ gives $q\mid B$. Thus $p^L\equiv1\pmod q$. Raise $3p^i=T\equiv1\pmod q$ to the same length to get $3^L\equiv1\pmod q$. The odd prime $q$ divides $3^{L/2}-1$ or $3^{L/2}+1$. The latter is even, so [either way](OPPeriodThree.lean#L69) $q^2\le3^L$.
- We know $R\mid3B$. At [three times the length](OPThirdRepeat.lean#L19), $\sigma(p^{3L-1})=B(1+p^L+p^{2L})$ is divisible by $3B$. In the opposite direction $\sigma(R)\mid p^k\mid p^{3L-1}$. The [square comparison](OPSquareLength.lean#L18) now yields $R\mid(3L)^2$.

Together these give [incompatible bounds](OPThreeScan.lean#L18)

$$
3p^k\le 3B=2m\le 2\cdot3^L(3L)^2 < 3p^k.
$$

The [growth estimate](OPGrowthThree.lean#L37) uses $2(3L)^2<4^k$ from $k=5$ onward and $12\le p$. This [excludes three](OPNotThreePower.lean#L18). Further, $v\mid\sigma(m)\mid 2n$ excludes every multiple of four by oddness. Consequently [every multiplier reaches five](OPMultiplierFive.lean#L36).

### The bound on all powers

For $k>0$ the complementary scan gives $5A\le\sigma(m)<2m$. Multiply by $A$ and use the fact that every dividing power of the same prime is at most $A$. The [result](OPFivePowers.lean#L39) is

$$
Q\mid n,\quad Q=p^h,\quad h>0\quad\Longrightarrow\quad 5Q^2<2n.
$$

For example $142^2+1=5\cdot37\cdot109$ passes $3Q^2<2n$ for every dividing prime power. It fails the new inequality at $109$. This still leaves the [existence question](#a-test-using-only-the-smaller-scan) for the complementary scan.

## Why five is impossible

Write $n=Am$ with $A=p^k$ the full power of $p$ removed from $n$, and $B=\sigma(A)$. We have $vA=\sigma(m)$ and $vB=2m$. Suppose $v=5$. The [prime multiplier argument](OPNotFivePower.lean#L18) gives $5\mid m$, $p\ne5$, and odd readings $p,m,\sigma(m)$. Hence $m$ is a square. There are two separate roles for five here. One full prime power of $m$ supplies five to $\sigma(m)$. A different full prime power of $m$ has base five.

### The power supplying five

Choose $q^j$ with $5\mid\sigma(q^j)\mid 5p^k$. The [even exponent test](OPDonorFive.lean#L69) forces $q\equiv1\pmod5$ and $5\mid j+1$. The return argument used at three works for [any prime length](OPDonorFive.lean#L22) under its stated divisibility and residue conditions. Here the first five terms sum to $5p^i>5$. If $j+1=5u$, the quotient of the full sum by this first block is both a divisor of $u$ and a sum of $u$ powers starting at one. Thus $u=1$.

The [split](OPFiveSplit.lean#L18) now gives
$$
m=q^4R,\qquad 1+q+q^2+q^3+q^4=5p^i,\qquad R\ \text{square},\qquad \sigma(R)\mid p^k.
$$
For instance $1+11+11^2+11^3+11^4=5\cdot3221$. The block alone is possible.

To read the class of $p$, multiply the positive rows below $p$ by $q$ and take remainders. Since $p\nmid q$, the images stay positive and distinct by cancellation. [Removing a row at a time](OPPeriodFiveReturn.lean#L28) shows that the product of these images has the original product's remainder. Cancelling the product gives [the return](OPPeriodFiveReturn.lean#L74) $q^{p-1}\equiv1\pmod p$. We also have $q^5\equiv1\pmod p$ and $q\not\equiv1\pmod p$, since otherwise $p$ would divide five. The [prime length comparison](OPPeriodFiveClass.lean#L41) gives $5\mid p-1$. Independently, $5B=2m$ leaves exactly one factor of two in $B$. Thus $p\equiv1\pmod4$ and $L=k+1$ is even. The first possible predecessor $20$ fails because $21=3\cdot7$. The [growth proof](OPForty.lean#L18) uses just $p\ge40$.

### The power of five itself

If $5^2$ were the full power, then $\sigma(25)=31$ would divide $p^k$. But $31$ is three modulo four and every power of $p$ is one modulo four. The [square root of the remainder](OPFiveLengthRoot.lean#L17) is therefore divisible by $25$, giving $5^4\mid m$. From $5B=2m$ we get $125\mid B$. As $5\mid p-1$, the [return calculation](OPFiveLength.lean#L19) forces $125\mid L$. Only $25\mid L$ and evenness are needed below.

Since $q\ne5$, we have $q\mid B$ and hence $p^L\equiv1\pmod q$. Raising $5p^i\equiv1\pmod q$ to length $L$ gives $5^L\equiv1\pmod q$. The [half-length comparison](OPPeriodFive.lean#L55) gives $q^2\le5^L$. Meanwhile $R\mid 5B$, and [repeating the block](OPPrimeRepeat.lean#L18) five times makes $5B$ divide $\sigma(p^{5L-1})$. The opposite divisibility $\sigma(R)\mid p^{5L-1}$ allows the square argument to give $R\mid(5L)^2$.

Together these force the [contradiction](OPFiveScan.lean#L18)
$$
5p^k\le 5B=2m\le 2\cdot25^L(5L)^2 < 5p^k.
$$
For the [strict inequality](OPGrowthFive.lean#L18), write $L=2j$. Then $j\ge25$ and $p^2\ge2\cdot25^2$, so $p^k\ge25^k2^{j-1}$. The comparison reduces to $10(10j)^2<2^{j-1}$. At $j=25$ the left side is $625000$ and the right side is $16777216$. Each next square is at most twice the current square.

### Three times the square

The [multiplier](OPTripleFull.lean#L16) exceeds five. For $k>0$ we therefore have $6A\le\sigma(m)<2m$. Cancelling two and multiplying by $A$ gives $3A^2<n$. Every [dividing prime power](OPTripleLimit.lean#L17) $Q>1$ is bounded by its full power, so
$$
Q\mid n,\quad Q=p^h,\quad h>0\quad\Longrightarrow\quad 3Q^2<n.
$$

At $n=268^2+1=5^2\cdot13^2\cdot17$ every power passes the previous bound $5Q^2<2n$, but $3\cdot169^2=85683>71825$. The strict bound excludes this endpoint. It leaves the [existence question](#a-test-using-only-the-smaller-scan) open.

## A cubic bound on every prime

For every prime divisor $p$ of a positive odd perfect $n$, the [new comparison](OPPrimeCubic.lean#L18) gives
$$
p^3<3n.
$$
If $p^2\mid n$, the [previous bound](#three-times-the-square) already gives $3p^4<n$. The issue is the [single occurrence](OPDonorLimit.lean#L18). Write $n=pm$ with $p\nmid m$. The two complementary equations then read
$$
\sigma(m)=pv,\qquad (p+1)v=2m.
$$
The [scan of $m$](OPDonor.lean#L18) supplies a full prime power $A=r^h$ whose divisor sum $B$ contains $p$. Since $B\mid\sigma(m)$, we can write
$$
B=pj,\qquad v=ji,\qquad i,j>0.
$$
The prime $r$ is odd. Set $L=r-1$. The [geometric identity](OPGeometric.lean#L18) gives $LB+1=rA$, or $L(B-A)+1=A$. Since $B\ge A$ and $L\ge2$, this forces $2B<3A$.

The crucial [second comparison](OPDonorWeight.lean#L18) is $A\le jv$. The power $A$ divides $(p+1)v$. If $r$ misses $p+1$, then $A\mid v$. If $r\mid p+1$, the [return from $p$ to $r$](OPDonorGap.lean#L18) gives $r\mid j+1$ because $B+j=(p+1)j$ and $B\equiv1\pmod r$. Thus $L\le j$. Compare the same product after multiplying by $L$,
$$
L(p+1)v=LBi+Lv=rAi+(Lv-i).
$$
Both the left side and $rAi$ are multiples of $A$. The [remaining difference](OPDonorGap.lean#L41) is positive since $i\le v$ and $L\ge2$. Hence $A\le Lv-i<jv$.

Now [cancel $j$](OPDonorRatio.lean#L19) from $2pj=2B<3A\le3jv$. This yields [the local comparison](OPDonorWeight.lean#L51) $2p<3v$. It uses only the scan on the odd complement and the two equations. Multiplying by $p$ gives $2p^2<3pv<6m$, which proves the claim after cancellation and multiplication by $p$.

Two [checks](test_examples.py) distinguish the steps. For $A=81$, $B=121$, $p=j=11$ and $v=297$, we have $81\mid12v$ but $81\nmid v$. The difference is $2v-27=7\cdot81$. These are local data. At the even perfect number $28$, the actual power $4$ supplies $7$ with $i=j=v=1$. The difference is zero and $7^3>3\cdot28$.

## When a prime cube reaches the divisor sum

Suppose $n$ is positive and odd, and $p$ is prime. The [exact comparison](OPCycleExact.lean#L37) gives
$$
\bigl(\sigma(n)=2n,\quad p\mid n,\quad 2n\le p^3\bigr)
\quad\Longleftrightarrow\quad
\begin{cases}
A=r^h \text{ for a prime } r,\quad n=pAC,\\
\sigma(A)=p,\quad \sigma(C)=A,\quad p+1=2C
\end{cases}
$$
where the right side asks for the existence of the indicated counts. The [cycle](OPCycleCases.lean#L18) only reads $A$ and $C$. Its definition requires neither a size bound nor any coprimality tests.

**Necessity.** A repeated factor $p$ would give $p^4<n$. Otherwise use the preceding equations $n=pm$, $\sigma(m)=pv$, $2m=(p+1)v$. The [full power](OPCycleSource.lean#L18) $A=r^h$ in $m$ has $\sigma(A)=pj$ with $j\mid v$. The multiplier $v$ and hence $j$ are odd. The [sharper comparison](OPDonorSharp.lean#L52) gives either $2A\le jv$ or $A=v$ and $j=1$.

- If $r\nmid p+1$, then $A\mid v$. Apart from $A=v$ and $j=1$, the product $jv$ is at least twice $A$.
- If $r\mid p+1$, then $r\mid j+1$. The quotient of $j+1$ by the odd prime $r$ is positive and even, so $2(r-1)\le j$. The positive multiple $(r-1)v-v/j$ of $A$ from the preceding argument gives $2A\le jv$.

In the first outcome $pj=\sigma(A)<2A\le jv$, hence $p<v$ and $p^3<2n$. In the second outcome take $C=m/A$. The two equations and multiplicativity yield $2C=p+1$ and $\sigma(C)=A$.

**Sufficiency.** The [reverse proof](OPCycleBack.lean#L18) recovers the coprimalities. Since $p=\sigma(A)$ is prime, $A>1$ and $A<p$. Also $C<p$. If $r\mid C$, then $r\mid p+1$, whereas $p\equiv1\pmod r$ and $r$ is odd. Thus $p,A,C$ are pairwise coprime and
$$
\sigma(pAC)=(p+1)pA=2pAC.
$$
In fact [the upper comparison is strict](OPCycleExact.lean#L18) since $(p+1)A\le(p+1)(p-1)<p^2$. The example $A=9$, $p=13$, $C=7$ illustrates the need for the second scan. We have $\sigma(9)=13$ and $14=2C$, yet $\sigma(7)=8$.

## A stronger bound for every prime divisor

For an odd perfect $n$ and **every** prime divisor $p$, [the bound is now](OPCycleBound.lean#L48)
$$
3p^3<7n.
$$
It suffices to handle the cycle, since outside it $p^3<2n$. Here the odd count $C>1$ has $\sigma(C)=r^h$. That [excludes three and five](OPDonorSmall.lean#L83) as values of $r$.

Indeed some full prime power $q^j$ of $C$ supplies $r$ in its divisor sum. The exponent $j$ is even because the sum for $C$ is odd. At $r=3$ and $r=5$ the earlier residue tests then force $q\equiv1\pmod r$ and $r\mid j+1$. The shorter sum $\sigma(q^{r-1})$ divides $\sigma(C)$ and [contains exactly one factor of $r$](OPDonorSmall.lean#L19). Its cofactor is greater than one, contradicting the pure power.

Hence $r\ge7$. The [geometric comparison](OPScanCeiling.lean#L18) with coefficient six gives $6p=6\sigma(A)<7A$. Multiply by $p^2$ and use $p^2 A<p(p+1)A=2n$. This proves the bound.

## Two distinct powers with the same prime sum

Keep the cycle $A=r^k$, $\sigma(A)=p$, $2C=p+1$, $\sigma(C)=A$, $n=pAC$ from the large prime case. The [new necessary condition](OPCubeTwo.lean#L18) is that **two different primes** $q,z$ dividing $C$ have full powers satisfying
$$
\sigma(q^j)=\sigma(z^v)=r.
$$
Here full means $q^j\mid C$ with $q^{j+1}\nmid C$, and likewise for $z$. Each of these two sums supplies exactly one copy of $r$.

### A return of the complementary product

The first scan gives $2(C-1)=rS$ with $S=1+r+\cdots+r^{k-1}$. In particular [$S\equiv1\pmod r$](OPCycleCoefficient.lean#L18), including $k=1$. Thus [$C$ is one modulo $r$ and differs from one modulo $r^2$](OPCycleOnce.lean#L19). Any [return](OPReturnOnce.lean#L18) $C^L\equiv1\pmod{r^2}$ must have $r\mid L$, by expanding to first order in $C-1$.

For a prime power $q^j$ in $C$ let $H=j+1$. Its sum $W$ divides $r^k$. The [length argument](OPDonorLength.lean#L37) gives $r\nmid H$. Otherwise the sum of length $r$ divides $W$ and forces $q^r\equiv1\pmod r$. The prime return gives $q\equiv1\pmod r$, so the sum of length $r$ has only one copy of $r$ despite being larger than $r$.

If $W\ne r$ then $r^2\mid W$, since $W>1$. The identity $q^H=1+(q-1)W$ gives a return of $q^j$ modulo $r^2$ at exponent $H$. These returns combine by multiplying exponents. The [descent](OPPurePeriod.lean#L19) therefore yields either a full power with exact sum $r$ or a return of the product at an exponent missing $r$. Applied to $C$ it [forces a first exact sum](OPCycleDonor.lean#L19).

### Why one exact sum cannot suffice

Remove that full power, writing $C=q^j M$. Suppose the descent on $M$ gives a return $M^L\equiv1\pmod{r^2}$ with $r\nmid L$. Since $C\equiv1\pmod r$ and $q^H=1+(q-1)r$, we have $M^H\equiv1\pmod r$. The same return at exponent $L$ holds for $M^H$. The [return test](OPFreeEqual.lean#L18) now gives $M^H\equiv1\pmod{r^2}$. Hence
$$
C^H\equiv (q^H)^j\pmod{r^2}.
$$
Expand both sides using the [first-order power law](OPSquareLinear.lean#L18), double and [cancel one factor of $r$](OPLinearCompare.lean#L18). This gives
$$
H\equiv 2j(q-1)\pmod r.
$$
Since $q$ is odd and $j$ is positive and even, the [strict inequalities](OPWeightBound.lean#L19) give $H<2j(q-1)<r$. This [excludes the return](OPWeightMiss.lean#L18). The descent must supply a second exact sum. Its prime base differs from $q$ because the whole power of $q$ was removed. The [two-power theorem](OPCycleTwo.lean#L28) restores both multiplicities in $C$.

The conditions have separate examples. For $r=7$ and $k=4$, the first scan gives the prime $2801$ and $C=1401$. The first correction is present, but $\sigma(1401)=1872\ne2401$. At $C=9$ the sum is exactly $13$. At $C=81$ it is $11^2$ and $81^5\equiv1\pmod{121}$. These last two cases illustrate the two outcomes of the descent. None closes the cycle.

## Combining every contribution

For any complete divisor reading at $C$, [a scan exists](OPWeightScan.lean#L40) in which a step removes a full prime power $q^j$ and leaves a complementary factor missing $q$. Fix $r$. The [scan rules](OPWeightScan.lean#L26) start at $(D,U)=(1,0)$ for the unit. Reassemble the factors in reverse order. A factor whose reading differs from $r$ leaves the pair unchanged. When $\sigma(q^j)=r$, put $H=j+1$ and $V=j(q-1)$ and take
$$
(D,U)\longmapsto(HD,VD+HU).
$$
Thus in ordinary labels $D$ is the product of the contributing lengths and $U$ is the sum of the $V$ values, each multiplied by all the other contributing lengths. There is no condition on the total $\sigma(C)$ in the construction.

Now suppose $r$ is an odd prime and $\sigma(C)\mid r^k$. For **every** such scan the [power comparison](OPWeightCorrection.lean#L31) supplies an auxiliary length $l$ with
$$
r\nmid D,\qquad r\nmid l,\qquad C^{Dl}\equiv1+rUl\pmod{r^2}.
$$
A skipped power returns to one at an exponent prime to $r$, absorbed into $l$. A contributing power satisfies $q^H=1+r(q-1)$. Raising to the common exponent and multiplying [adds the two corrections](OPCorrection.lean#L56), since their product is divisible by $r^2$.

In the cycle $2C\equiv2+r\pmod{r^2}$. Comparing the two readings of $C^{Dl}$ cancels one factor of $r$ and then $l$. The [cycle comparison](OPCycleWeight.lean#L43) gives
$$
2U=D+B,\qquad r\mid B,\qquad r\le B.
$$
Indeed the scan forces $U=0$ or $D\le U$. The first alternative contradicts $r\nmid D$. The [witness at a large prime divisor](OPCubeWeight.lean#L19) includes both the scan and this positive multiple.

## Which lengths can contribute

Each contributing length $H$ is [prime](OPExactLength.lean#L19) because a proper nonunit divisor of $H$ would give a shorter sum strictly between one and $r$ dividing $r$. The [return at exponent $r-1$](OPExactOrder.lean#L19) forces $H\mid r-1$. Equal lengths would force [equal bases](OPExactBase.lean#L65), which removal of the whole power prevents. Multiplying the distinct lengths gives [$D\mid r-1$](OPWeightLengths.lean#L34).

With two distinct contributing bases, [length three is impossible](OPSquareExcluded.lean#L19). If $r=q^2+q+1=\sigma(z^{2a})$, write $w=z^a$. The comparison $w^2\le r<(q+1)^2$ gives $w\le q$. Equality would make $z$ divide the distinct prime $q$. Also $w+1$ is even, hence cannot equal $q$. Yet $q\mid r-1$ and $z^{2a+1}=1+(z-1)r$ give $w^2\equiv1\pmod q$. Neither $w-1$ nor $w+1$ can be a multiple of $q$.

Every contributing power now has [$j\ge4$ and $q^4<r$](OPExactFour.lean#L19). Since the two lengths differ, at least one is at least seven. Increasing the base and exponent can only increase the sum, so the [smallest possible comparison](OPLongExact.lean#L50) is
$$
r\ge\sigma(3^6)=1093.
$$

## A bound from the sixth power of three

The [bound for each prime divisor](OPPrimeNarrow.lean#L19) of an odd perfect count is
$$
546p^3<1093n.
$$
The coefficients are [recovered from the same scan](OPScaleWitness.lean#L19) by writing $\sigma(3^6)=2g+1$. When $p^3<2n$ the claim follows immediately. Otherwise the cycle supplies $A=r^k$, $\sigma(A)=p$, $2C=p+1$ and $n=pAC$. The geometric sum and $r\ge1093$ give $1092p<1093A$. Hence $1092p^3<1093p^2A<1093\cdot2n$. This argument uses the two distinct powers independently of the simultaneous correction.

An [alternative paper argument](CYCLE-ARGUMENT.md) bounds $B$ strictly below $r$ using the number of contributing lengths and their product. The [formal exclusion](#why-every-prime-cube-is-smaller-than-the-sum) instead compares two powers with the same length.

## Repeated lengths in the same cycle

Suppose $r$ is an odd prime and $\sigma(C)\mid r^k$. Let $q^j$ be the full power of a prime dividing $C$. Its sum can contain several copies of $r$. Even then [the length $H=j+1$ is prime](OPPureLength.lean#L32). The [return of $q^j$](OPPureOrder.lean#L19) modulo $r$ at exponent $H$ cannot hold at any exponent missing $H$.

Now impose $C\equiv1\pmod r$, as required in the cycle. Remove $q^j$. If every remaining block had another length, the [descent on the complement](OPLengthRest.lean#L18) would give a return at an exponent missing $H$. Since the whole product returns to one, that exponent would also work on the removed block. Thus [another prime has exactly the same multiplicity](OPLengthPair.lean#L18).

If $\sigma(q^j)=r$, the [second prime](OPLengthRepeat.lean#L18) is larger and satisfies $r^2\mid\sigma(z^j)$. Two exact sums of the same length would have the same base. A smaller base would give a positive sum below $r$ divisible by $r$. This explains how distinct lengths in the exact contributions coexist with repeated lengths in the complete scan. At $C=81$ the sum $121$ illustrates a prime length with two copies of $11$. It does not meet the whole-product return since $81\equiv4\pmod{11}$.

## The exponent and the predecessor of the prime

Even without the return modulo $r$, the condition $\sigma(C)\mid r^k$ makes [$C$ idempotent modulo $r-1$](OPIdempotentSum.lean#L18). For a full power $Y=q^j$ its sum is one modulo $r-1$. Multiply the geometric identity by $q-1$ to obtain $qY\equiv q$. Multiplication by $q^{j-1}$ gives $Y^2\equiv Y$. The complete scan multiplies these identities. For example, $C=9$ has sum $13$ and $9^2\equiv9\pmod{12}$.

In the cycle $2C=p+1$ and $p=\sigma(r^k)$. Hence $p^2\equiv1$ and $p\equiv k+1$ modulo $r-1$. The [index comparison](OPCycleIndex.lean#L19) gives
$$
k+1\ \text{prime},\qquad (k+1)^2\equiv1\pmod{r-1},\qquad r<(k+1)^2.
$$
Every exact base $q$ divides $r-1$ [exactly once](OPCycleBase.lean#L18), since $r-1=q\,\sigma(q^{j-1})$. For any positive divisor of $r-1$, divisibility of $p+1$ is [equivalent to divisibility of $k+2$](OPCycleBase.lean#L38). In particular each such $q$ [divides $k+2$](OPCycleBase.lean#L55).

The [combined statement](OPCubeIndex.lean#L19) takes the same prime divisor $p$ of a hypothetical odd perfect $n$ with $2n\le p^3$ and returns all these restrictions on a single cycle.

## Why every prime cube is smaller than the sum

Assume the cycle exists. Write $A=r^k$, $\sigma(A)=p$, $\sigma(C)=A$, $2C=p+1$ with $C$ odd and $r,p$ odd primes. Take an exact contribution $\sigma(q^j)=r$ from a full prime power in $C$. The [repeated length](#repeated-lengths-in-the-same-cycle) gives another full power $z^j$ in $C$ with $q<z$ and $\sigma(z^j)=r^a$ for $a\ge2$. We will bound the same $z$ on both sides.

### The second prime reaches the first sum

Let $H=j+1$. Both $q^H$ and $z^H$ are one modulo $r$. The exact sum gives $q^i<r$ for $0\le i<H$ and $q^i>1$ at positive indices. We also have $H\mid r-1$. If $z<r$, its row differs modulo $r$ from each $q^i$, since it is a prime larger than $q$ and the displayed powers are all below $r$.

Here is how to see the contradiction using only sums and multiplications. For $0\le i<H$ start with weight $U_i(0)=0$. Maintain [two equal readings](OPRootLine.lean#L28)
$$
q^i U_i(t)+z^t=zU_i(t)+(q^t)^i.
$$
Take their common value for $U_i(t+1)$. Expanding gives the identity at the next step. The [sum of the new weights](OPRootTraceStep.lean#L18) is $z$ times the old sum plus $\sum_{i<H}(q^t)^i$. At $t=0$ the added sum is $H$. For $0<t<H$ it vanishes modulo $r$, since multiplying by $q^t-1$ gives $q^{tH}-1$ and $q^t$ differs from one. Thus [the final total](OPRootRemainder.lean#L26) is nonzero modulo $r$. At $t=H$ both offsets are one modulo $r$, so each differing row forces its weight to vanish. [This contradicts the total](OPRootExhaust.lean#L38).

Hence [$r\le z$ and $r\not\equiv1\pmod z$](OPRepeatedReturn.lean#L19). The second assertion follows because $0<r-1<z$.

### The two return laws

Reducing $\sigma(z^j)=r^a$ modulo $z$ gives $r^a\equiv1$. Also $z\mid C$, so $p\equiv-1\pmod z$. Put $g=k+1$. The identity $r^g=1+(r-1)p$ gives the [second law](OPOrbitSum.lean#L18)
$$
r+r^g\equiv2\pmod z.
$$
For each $0\le t<z$ let $R_i(t)$ be the remainder of $tr^i$ modulo $z$. This sequence repeats after $a$ steps. Its two later readings at $i+1$ and $i+g$ sum to twice the current one modulo $z$.

Record just the quarter of the interval $[0,z)$ occupied by each of the first $a$ readings. If $z>4^a$, [two different starts](OPOrbitMatch.lean#L19) $t,u$ have all the same digits. Repetition extends the agreement to every index. Write $D_i=z+R_i(t)-R_i(u)$. The difference from $z$ has magnitude less than $z/4$. Thus $2D_i-D_{i+1}-D_{i+g}$ has magnitude less than $z$ and is divisible by $z$. The [exact equality](OPQuarterLift.lean#L41) follows. The Lean proof compares positive sums after removing the equal digits.

At a maximum of the periodic sequence $D$, both later readings must be maximal. In particular the next one is maximal. [Stepping through the period](OPPeak.lean#L77) gives $D_0=D_1$, hence $t+ur\equiv u+tr\pmod z$. Since $z$ is prime and $t,u$ differ modulo $z$, this forces $r\equiv1$, a contradiction. This proves the [upper bound $z\le4^a$](OPOrbitBound.lean#L47).

### Closing the cycle

The [size comparison](OPRepeatedSize.lean#L57) forces $q^a\le z$. Indeed
$$
(q^a)^j=(q^j)^a<r^a=\sigma(z^j)\le(z+1)^j.
$$
The last inequality follows inductively by multiplying the previous sum by $z$ and adding one. Together the bounds give $q^a\le4^a$, hence [$q\le4$](OPOrbitDonor.lean#L19). Every exact contribution to the [same cycle](OPOrbitRepeat.lean#L18) must therefore have base three. This contradicts the [two distinct exact contributions](OPCycleTwo.lean#L28).

The [exclusion](OPCycleImpossible.lean#L18) applies to the three readings themselves. [Returning to the original odd endpoint](OPPrimeStrict.lean#L19) and the earlier case split gives
$$
\boxed{p^3<2n\ \text{for every prime }p\mid n\text{ of an odd perfect }n.}
$$
The [strict inequality](OPPrimeStrict.lean#L44) leaves open whether an odd perfect count exists with all its primes below that threshold.
