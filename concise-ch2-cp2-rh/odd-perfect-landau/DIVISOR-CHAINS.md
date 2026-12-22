# How the divisor sum forces four distinct primes and a fourth power

[Jump to the fourth prime](#four-distinct-primes) · [Prime fourth power](#a-prime-fourth-power) · [Recovering a power](#recovering-a-missing-full-power) · [Power bound](#three-times-the-square) · [Prime bound](#why-every-prime-cube-is-smaller-than-the-sum) · [Public theorem](OPReturn.lean#L4191) · [Input and checks](README.md#input-and-checks)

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

## Why the multiplier reaches seven

Take a full prime power $A=p^k$ with $k>0$ in a positive odd perfect count $n=Am$, so $p\nmid m$. Put $B=\sigma(A)$ and $L=k+1$. If the common multiplier were six, the [two readings](OPStairMultiplier.lean) would give
$$
\sigma(m)=6A,\qquad m=3B.
$$

### The exceptional power is five

Exactly one factor of two in $\sigma(m)$ gives $m=s^jR$ with $s$ prime, $s\equiv1\pmod4$, $j$ odd and $R$ a square prime to $s$. Thus $s\ge5$ and $3\mid R$. The odd reading $\sigma(R)$ divides $3A$. Every [full power](OPHexBlock.lean) $q^h$ in $R$ has reading greater than three, hence divisible by $p$. So $q^{h+1}\equiv1\pmod p$ at an odd length.

Consequently [both $R$ and three](OPHexRest.lean) return to one modulo $p$ at odd lengths. Since $B\equiv1\pmod p$, so does [$s^j=3B/R$](OPHexReturn.lean). Thus $s$ itself returns at an odd length. Write $j=2i+1$. The [factor](OPHexHalf.lean) $s^{i+1}+1$ of $\sigma(s^j)$ misses $p$, since raising $s^{i+1}\equiv-1$ to that odd length would give $1\equiv-1$. Hence $s^{i+1}+1\mid6$. Its [lower bound](OPHexFive.lean) forces [$s=5$ and $j=1$](OPHexSpecial.lean). [Cancelling $\sigma(5)=6$](OPHexSplit.lean) leaves
$$
5R=3B,\qquad \sigma(R)=A.
$$

### The square is too small

Since $R$ is a square divisible by three, $9\mid R$ and $3\mid B$. Also $B$ is odd, so $k$ is even. The [test at three](OPDonorThreeLength.lean) gives $p\equiv1\pmod3$ and $3\mid L$. Thus $R\mid3B\mid(p-1)B=p^L-1$.

For each full power $q^h$ in $R$, its reading divides $A$, so it is a power of $p$ and returns to one at length $L$ modulo $q^h$. Since $\sigma(q^h)=1+q\sigma(q^{h-1})$ and $q\nmid\sigma(q^{h-1})$, the [return law](OPReturnOrder.lean) gives $q^{h-1}\mid L$. Since $h\ge2$, [assembling the powers](OPStairSquare.lean) gives $R\mid L^2$. But $p\ge5$ and $k\ge2$, so [growth](OPPowerGrowth.lean) gives the [contradiction](OPStairResidual.lean)
$$
2L^2<p^k\le B\le2R\le2L^2.
$$

The [previous bound](OPTripleFull.lean) was $v>5$. Now [$v\ge7$](OPStairMultiplier.lean), hence $7A\le\sigma(m)<2m$. Every [dividing prime power](OPStairLimit.lean) $Q=p^h$ with $h>0$ satisfies $Q\le A$, giving
$$
\boxed{7Q^2<2n.}
$$
For example, $1925=5^2\cdot7\cdot11$ passes $3Q^2<n$ for every such power but fails the new bound at $Q=25$. At $m=405=5\cdot3^4$ the equation $\sigma(m)=6\cdot 11^2$ holds, yet $3\sigma(11^2)=399$. The second reading matters even after the exceptional power has been identified.

## Why the multiplier reaches nine

Keep $A=p^k$, $B=\sigma(A)$, $L=k+1$ and $n=Am$. A multiplier of seven would give
$$
\sigma(m)=7A,\qquad 2m=7B.
$$
The [prime multiplier argument](OPNotFivePower.lean) puts seven in $m$. The first reading is odd, so $m$ is a square. The second puts exactly one factor of two in $B$, hence $p\equiv1\pmod4$ and $p\ge5$.

### Seven in the count

Let $7^h$ be the full power in $m$. Its reading misses seven and therefore divides $p^k$. At $h=2$ this would put $3\mid57=\sigma(7^2)$ into $p^k$, contrary to $p\equiv1\pmod4$. Since $h$ is even, [the square root contains two sevens](OPSeptLengthRoot.lean). Thus $7^3\mid B$.

Now $p^L=1+(p-1)B$ returns to one modulo $7^3$. So does $\sigma(7^h)$ raised to length $L$, since the reading is a power of $p$. Its difference from one has exactly one factor of seven. The [return order](OPSeptLengthOrder.lean) forces $49\mid L$. The [growth argument](OPSeptLength.lean) needs only $L\ge25$.

### Seven in the reading

[Separate](OPSeptSplit.lean) the full power $Y=q^j$ supplying seven to $\sigma(m)$. Here $q\ne7$. Write
$$
m=YC,\qquad W=\sigma(Y),\qquad V=\sigma(C).
$$
We have $WV=7A$, $7\mid W$, $V\mid A$, $q^2\le Y$ and $C$ is a square divisible by $49$. Two constraints now act on these same factors.

1. **A return at the residual square.** Since $7\mid B$, [repeating the return](OPSeptRepeat.lean) seven times gives $7B\mid p^{7L}-1$. Indeed $p^L=1+(p-1)B$, and the sum of the seven powers of $p^L$ starting at one is divisible by seven. Now $C\mid7B$ and $V\mid A$. The [same square argument](OPSeptBound.lean) used for six gives $C\mid(7L)^2$.
2. **An exact gap at the other power.** We have $Y\mid7B$, so $7pA\equiv7\pmod Y$. Also $(q-1)W=qY-1$. Substituting $WV=7A$ and multiplying by $q-1$ gives the [positive multiple](OPSeptGap.lean)
   $$
   Y\mid pV+7(q-1).
   $$
   If $q\le14$, then $7(q-1)\le98\le pV$ since $V\ge C\ge49$. Otherwise $14q\le q^2\le Y$. Either way [$Y\le2pV$](OPSeptGapLimit.lean).

For example, $\sigma(53^2)=7\cdot409$ with $409\equiv1\pmod4$. At $L=1378$ the [local gap test](test_examples.py) holds with $V=409^{1376}$, yet $49\nmid L$. The example tests the two product identities used in the gap calculation.

### Comparing the same remainder

Since $Y\le W$ and $A\le B$, we have $YV\le WV=7A\le7B=2YC$. Thus $V\le2C$. Together the [two upper bounds](OPSeptCap.lean) give
$$
A\le B\le m=YC\le 2pVC\le4pC^2.
$$
But $C\le(7L)^2$ and $L\ge25$. The [earlier growth calculation](OPGrowthFiveDouble.lean) gives $4C<10(10L)^2<2^k$. Cancelling two, squaring, then using $p\ge5$ gives $4C^2<4^{k-1}\le p^{k-1}$. Multiplication by $p$ yields [the opposite strict inequality](OPSeptGrowth.lean). This [excludes seven](OPSeptScan.lean).

The multiplier cannot be divisible by four since it divides $2n$ and $n$ is odd. [Excluding eight](OPSeptNine.lean) gives $v\ge9$. Thus $9A\le\sigma(m)<2m$, and [every dividing prime power](OPSeptLimit.lean) $Q>1$ satisfies
$$
\boxed{9Q^2<2n.}
$$
For example, $n=3^5\cdot7\cdot11\cdot13$ satisfies $4p^3<n$ and $4Q^2<n$ at every prime and dividing power. It fails the new comparison at $Q=3^5$. The necessary condition leaves odd perfect existence open.

### A bound for every odd prime multiplier

The comparison at seven also gives a [general bound](OPPrimeScale.lean). If $\sigma(m)=SA$ for an odd prime $S$, then $2m=SB$. The [same split](OPSeptSplit.lean) gives $m=YC$ with $Y=q^j$ supplying $S$ and $C$ a square divisible by $S^2$. Write $V=\sigma(C)$. The [return at length $SL$](OPSeptBound.lean) gives $C\mid(SL)^2$. Since $V\ge S^2$ and $p\ge2$, the [gap comparison](OPSeptGapLimit.lean) gives $Y\le2pV$. With $V\le2C$ we obtain
$$
A<m=YC\le4pC^2\le4p(SL)^4.
$$

### An odd prime multiplier occurs exactly twice

Now compare the return length with the multiplier itself. The parity test on $B$ and the earlier multiplier bound give [$p,S\ge5$](OPPrimeScaleFloor.lean). Suppose $S^2\le L$. Then $25\le L$ and $(SL)^2\le L^3$. The [doubling comparison](OPPrimeScaleDouble.lean) gives $4L^3<2^{L-1}$. It starts with the [square of $10\cdot25$](OPPrimeScaleBase.lean) at length 25. At each [successor](OPPrimeScaleStep.lean), the increase of the cube is at most $5L^2\le L^3$. Thus $2(SL)^2<2^{k-1}$. Squaring and multiplying by $p$ gives
$$
4p(SL)^4 < p\,4^{k-1}\le p^k.
$$
This contradicts the complementary bound. Hence [$k+1<S^2$](OPPrimeScaleShort.lean).

The two readings force $S\mid m$ and $m$ square. If $S^4\mid m$ then $S^3\mid B$ by $2m=SB$. The full power of $S$ in $m$ has divisor sum dividing $A$. That sum minus one has exactly one factor of $S$. Applying the [return order](OPPrimeScaleOrder.lean) would give $S^2\mid L$, impossible by the strict length comparison. Write the root of $m$ as $Sw$. Then $S$ misses $w$, so it also misses $w^2$. This proves the [exact factorization and reading](OPPrimeScaleExact.lean)
$$
m=S^2w^2,\qquad S\nmid w,\qquad \sigma(S^2)=S^2+S+1=p^h,\quad 1\le h\le k.
$$
In particular the period of $S$ modulo $p$ is three, since $p\ne3$. Thus $p\equiv1\pmod3$ as well as $p\equiv1\pmod4$. This restricts every odd prime multiplier at once. It does not rule them all out.

## Why the multiplier exceeds nine

Suppose the [two readings](OPNonaMiss.lean) give $\sigma(m)=9A$ and $2m=9B$. Then $m$ is a square divisible by nine, $p\ne3$, and $B$ contains exactly one factor of two. Thus $p\equiv1\pmod4$ and $L=k+1$ is even.

### The two squares supplying three

Each [full power supplying three](OPTriDonor.lean) contributes exactly one three. [Removing both](OPTriSplit.lean) gives distinct primes $q,y\equiv1\pmod3$ and a square $C$ with
$$
m=q^2y^2C,\quad 9\mid C,\quad V=\sigma(C)\mid A,\quad
q^2+q+1=3p^h,\quad y^2+y+1=3p^i.
$$
Order them so $0<h\le i$, hence $q<y$. Since $p\mid q^2+q+1$ and $p\ne3$, the [order of $q$ modulo $p$](OPPeriodFiveClass.lean) is three. Thus $p\equiv1\pmod3$ and [$p>12$](OPTwelveBound.lean).

Subtracting the readings gives $p^h\mid(y-q)(y+q+1)$. Both factors contain three. If $p$ divided both, it would divide $2q+1$ and hence $4(q^2+q+1)-(2q+1)^2=3$. Thus [one factor](OPNonaPairPower.lean) contains $3p^h$. Comparing with $y+q+1$ gives [$q^2\le y$ and $p^h\le y$](OPNonaPair.lean).

As before, $q^2y^2V\le9A\le2m$ gives $V\le2C$. Now $y^2\mid3B$ and $\sigma(y^2)p^hV=3A$. Applying the [gap comparison at $y^2$](OPNonaSide.lean) gives $y^2\le2p^{h+1}V\le4pyC$. Hence $y\le4pC$ and the [upper bound](OPNonaUpper.lean) is
$$
A\le m\le y^3C\le(4pC)^3(4C).
$$

### Three in the count

Let $3^a$ be the full power in $m$. Its reading misses three, so it divides $A$. At $a=2$ we have $\sigma(9)=13$, forcing $p=13$. Write $m=9x^2$. Then $B=2x^2\equiv1\pmod{13}$ would give [$2^6\equiv1\pmod{13}$](OPNonaLengthTwo.lean) since $x^{12}\equiv1\pmod{13}$. This contradicts $64\equiv-1\pmod{13}$. At $a=4$ the reading [$121=11^2$](OPNonaFour.lean) forces $p=11$, contrary to $p\equiv1\pmod4$. Thus $3^6\mid m$ and $3^4\mid B$.

Both $p$ and the power of $p$ given by $\sigma(3^a)$ return to one at length $L$ modulo $3^4$. Since $\sigma(3^a)-1$ contains exactly one three, the [return order](OPNonaLengthOrder.lean) gives $27\mid L$. Writing $L=2j$ gives [$27\mid j$](OPNonaHalf.lean), so $j\ge27$, which supplies the needed $j\ge25$.

Starting with $p^L-1=(p-1)B$, [cubing twice](OPNonaRepeat.lean) gives $9B\mid p^{9L}-1$. Each cubing adds a factor divisible by three. Since $C\mid9B$ and $V\mid A$, the [square argument](OPNonaLower.lean) gives $C\mid(9L)^2$. Now $2C\le8(10j)^2<2^{j-1}$ by the [doubling comparison](OPGrowthFiveDouble.lean). [Squaring twice](OPNonaGrowth.lean) gives
$$
(4C)^4\le2^{2L}<8^{k-3}\le p^{k-3},
$$
since $L>12$ gives $2L<3(k-3)$. Multiplying by $p^3$ [contradicts the upper bound](OPNonaScan.lean).

### Five times the square

The [multiplier](OPNonaMultiplier.lean) now reaches at least ten. Thus $10A\le\sigma(m)<2m$ and $5A<m$. Every [dividing prime power](OPNonaLimit.lean) $Q>1$ is at most its full power $A$, giving
$$
\boxed{5Q^2<n.}
$$
For example, $n=3^4\cdot5\cdot7\cdot11=31185$ passes $9Q^2<2n$ for every such power. It fails the new bound at $Q=81$, where $5Q^2=32805$. This necessary condition leaves odd perfect existence open.

## Why every common multiplier is composite

Fix any full power $A=p^k>1$ in an odd perfect $n=Am$. Write $B=\sigma(A)$. Suppose the common multiplier is a prime $S$. Since $S>9$, it is odd. The [exact reading](OPPrimeScaleExact.lean) gives
$$
\sigma(m)=SA,\qquad 2m=SB,\qquad m=S^2w^2,\qquad S^2+S+1=p^h.
$$
Since $B$ contains exactly one factor of two, [$k+1=2J$ with $J$ odd](OPSpanLength.lean). The congruences $p\equiv1$ modulo three and four give [$p>12$](OPTwelveBound.lean).

### The return at half the length

The reading $p^h$ lies strictly between $S^2$ and $(S+1)^2$, so [$h$ is odd](OPSpanOdd.lean). It also gives $p^h\equiv1\pmod S$. An earlier positive return at $a<h$ would make both $p^a$ and $p^{h-a}$ at least $S+1$. Their product would then reach $(S+1)^2$, contradicting the square reading. Thus [$h$ divides every return length](OPSpanOrder.lean).

Since $S^2\mid m$ and $2m=SB$, we have $S\mid B$. Thus $p^{2J}=1+(p-1)B$ returns to one modulo $S$. The odd divisor $h$ of $2J$ divides $J$, giving [$p^J\equiv1\pmod S$ and $S^2\le p^J$](OPSpanRoot.lean). In the [split reading](OPSpanSplit.lean)
$$
B=\sigma(p^{J-1})(p^J+1),
$$
the second factor is two modulo $S$. Thus $S$ divides the first. This [excludes $J=1,3$](OPSpanFive.lean). At one the first factor is one. At three, $S\mid p^2+p+1$ would give $S\equiv1\pmod3$ and hence $3\mid S^2+S+1=p^h$. So $J\ge5$.

### Two bounds on the shorter quotient

Write $\sigma(p^{J-1})=Si$ and $p^J+1=2T$. Cancelling $2S^2$ in $2m=SB$ gives [$w^2=iT$](OPSpanPrice.lean), and $2i\le Si\le(p-1)Si=p^J-1$ gives $i\le T$. Independently, [remove the full power](OPSpanDonor.lean) $Y=q^j$ supplying $S$ to $\sigma(m)$. The [residual square](OPSpanRemainder.lean) $C=S^2u$ divides $(2SJ)^2$ by the earlier return comparison. Cancelling $S^2$ and using oddness gives
$$
iT=Yu,\qquad u\mid J^2.
$$
If $q\mid i$, the identity $p^J-1=(p-1)Si$ gives $p^J\equiv1\pmod q$, so the odd prime $q$ misses $T$. Thus $Y$ divides one quotient in full and [the other divides $u$](OPSpanOther.lean). Either way $i\le u\le J^2$.

The [shorter reading](OPSpanCost.lean) also gives $p^{J-1}\le Si$, so
$$
p^{2J-2}\le S^2i^2\le p^J J^4.
$$
Cancelling $p^J$ contradicts [$J^4<p^{J-2}$](OPSpanGrowth.lean). At five, $5^4<12^3$. Each successor multiplies the fourth power by at most four while the other side grows by $p$.

This [excludes every prime multiplier](OPSpanMiss.lean). For each full power the [recovered common divisor](OPSpanComposite.lean) therefore satisfies
$$
\boxed{v=\gcd(2m,\sigma(m))=qr>9,\qquad q\text{ prime},\quad r>1.}
$$
The factors $q$ and $r$ may coincide. Whether composite multipliers can satisfy all the readings together remains open.

## Why the multiplier reaches fourteen

The multiplier $v$ exceeds nine and is composite. The smallest remaining candidate, ten, would give [two equations](OPDecaTen.lean) at the same full prime power $A=p^k$ of $n=Am$,
$$
m=5\sigma(A),\qquad \sigma(m)=10A.
$$
Both $m$ and $A$ are odd, so $\sigma(m)$ has exactly one factor of two. The [exceptional power](OPDecaSplit.lean) in $m=s^jR$ has $s$ prime, $s\ge5$, $j$ odd, $s\nmid R$ and $R$ a square. Its reading is even, so $\sigma(R)$ divides $5A$. Where does the factor five of $m$ occur?

**If $s=5$**, the [odd exponent](OPDecaFiveSource.lean) puts three in $\sigma(5^j)$ and hence in $10A$. Thus $p=3$. Five misses its own reading, forcing $5\mid\sigma(R)$. Consequently $\sigma(R)=5\cdot 3^a$ for some $a\ge0$. The [earlier split at five](OPFiveSplit.lean) would give a full fourth power in $R$ whose reading is divisible by three. At any prime $q$, the sum $1+q+q^2+q^3+q^4$ is nonzero modulo three. This [excludes the first case](OPDecaFive.lean).

**If $s\ne5$**, five divides $R$. Every nonunit full power $q^h$ of $R$ has an odd reading dividing $5A$. Its exponent is even, so the power itself reaches nine. Its [reading exceeds five](OPDecaBackBlock.lean) and therefore contains $p$. Each such $q$ returns to one modulo $p$ at the odd length $h+1$. Thus both $R$ and five return at odd lengths. Since $\sigma(A)$ is one modulo $p$, the identity $s^jR=5\sigma(A)$ gives [an odd return for $s^j$](OPDecaBack.lean). Write $j=2i+1$. As in the exclusion of six, $s^{i+1}+1$ divides $\sigma(s^j)$ and misses $p$. It must divide ten. A divisor of ten above five is ten, so $s^{i+1}=9$, [impossible for a prime at least five](OPDecaBackImpossible.lean).

Here are two [examples](test_examples.py) that pass the first equation and the required shape of $m$.

| $A$ | $m=5\sigma(A)$ | $\sigma(m)$ | $10A$ |
|---|---|---|---|
| $3^4$ | $5\cdot11^2$ | $798$ | $810$ |
| $11^4$ | $3221\cdot5^2$ | $99882$ | $146410$ |

An [odd composite above nine](OPDecaLimitOdd.lean) reaches fifteen. An even multiplier above ten has odd half because $4\nmid v$. Thus [$v\ge14$](OPDecaLimitMultiplier.lean) in either case. The reduced gap is positive, so $14A\le vA=\sigma(m)<2m$. Multiplying $7A<m$ by $A$ and comparing each prime power with its full power gives the [strict bound](OPDecaLimit.lean)
$$
\boxed{7Q^2<n\quad\text{for every prime power }Q>1\text{ dividing }n.}
$$

## Why the multiplier exceeds fourteen

Fix a full prime power $A=p^k$ in an odd perfect count $n=Am$ and put $B=\sigma(A)$. The [case $v=14$](OPFortMiss.lean) would require both
$$
m=7B,\qquad \sigma(m)=14A.
$$
They can hold separately. At $A=11^2$ we have $7B=7^2\cdot19=931$ with reading $1140\ne14A$. At $A=31$ the count $m=13\cdot5^2=325$ has reading $434=14A$, but $7B=224$.

**Which power supplies the factor two?** The single two in $\sigma(m)$ gives $m=s^jR$ with $s\equiv1\pmod4$ prime, $j$ odd, $R$ a square and $s\nmid R$. As $s\ne7$, seven divides $R$. Each nonunit full power of $R$ has an odd reading dividing $7A$. That reading [exceeds seven](OPFortBackBlock.lean) and contains $p$. The same [odd return argument](OPFortBackReturn.lean) as for ten now applies to seven and to all of $R$. Consequently $s^j$ has an odd return modulo $p$.

Write $j=2i+1$. The [half-length factor](OPFortBackSpecial.lean) $s^{i+1}+1$ divides $\sigma(s^j)$ and misses $p$. This even divisor of fourteen exceeds two, so it is fourteen. Since $s\ge5$, $i>0$ would give $s^{i+1}\ge25$. Hence [$s=13$ and $j=1$](OPFortBack.lean). Cancellation leaves
$$
13R=7B,\qquad 7\mid R,\qquad \sigma(R)=p^k.
$$

**How long is the return?** Put $j'=k+1$. Seven divides the square $R$, so $49\mid R$ and $7\mid B$. Since $B$ is odd, $j'$ is odd. The return $p^{j'}\equiv1\pmod7$ [rules out $p=3$](OPFortLengthBase.lean), because $3^3+1=4\cdot7$. If seven occurred exactly twice in $R$, the factor $\sigma(7^2)=57$ of $p^k$ would force $p=3$. Thus [$7^4\mid R$](OPFortLengthRoot.lean) and $7^3\mid B$.

The full power of seven in $R$ has a reading that is a power of $p$. Its predecessor is divisible by seven exactly once. Returning that reading to one modulo $7^3$ at length $j'$ therefore [forces $49\mid j'$](OPFortLengthOrder.lean). The [comparison](OPFortLength.lean) uses just $j'\ge25$ and $p\ge5$.

**Where the equations conflict.** The [repeated return](OPSeptRepeat.lean) puts $7B$ in $p^{7j'}-1$ as a divisor. From $\sigma(R)=p^k$ and $R\mid 7B$, the [square comparison](OPStairSquare.lean) gives $R\mid(7j')^2$. The [growth comparison](OPSeptGrowth.lean) now gives the [contradiction](OPFortBound.lean)
$$
A\le B\le m=13R\le4pR^2<A.
$$
Here $R\ge7$ supplies $13\le4pR$. This excludes fourteen. No assumption about the distribution of primes enters.

**Keep the divisor sum.** The [multiplier is at least fifteen](OPFortLimitMultiplier.lean), and the original product gives $2n=vA\sigma(A)$. Any nonunit dividing power $Q$ of $p$ satisfies $Q\le A$ and [$\sigma(Q)\le\sigma(A)$](OPFortLimitRead.lean). Keeping the [first two terms](OPFortLimitSum.lean) gives
$$
\boxed{15Q^2<15Q(Q+Q/p)\le15Q\,\sigma(Q)\le2n.}
$$
At $Q=25$, $n=5675$ passes the two-term inequality but fails the full sum test. The [strict square bound](OPFortLimit.lean) is a consequence. These are necessary conditions. The next case is fifteen.

## An odd multiplier with exactly one three

Let $n=Am$ be odd perfect, with $A=p^k>1$ a full prime power. Write $B=\sigma(A)$. The [general obstruction](OPQuinObstruction.lean) uses both readings
$$
\sigma(m)=3FA,\qquad 2m=3FB
$$
for **any odd $F$ not divisible by three**. It forces a prime $r\mid F$ with $r\equiv1\pmod3$. The proof does not assume $F$ is prime. For example it rules out $F=5,11,17,25,55,125$. At $F=35$ the prime seven supplies the required class even though $35$ itself is two modulo three.

**Where three enters.** As $\sigma(m)$ is odd, $m$ is a square. Three divides $m$ and hence $9\mid m$. The second equation gives $3\mid B$ and $p\ne3$. The same equation makes $B$ even with exactly one two, so $k+1=2J$ with $J$ positive and odd.

Take a full power $q^j$ of $m$ supplying three. The exponent is even and the [donor comparison](OPQuinClassSource.lean) gives $3\mid j+1$ and $q\equiv1\pmod3$. The shorter reading $S=q^2+q+1$ divides $\sigma(m)$. A prime shared by $S$ and $F$ is one modulo three and finishes the proof. Otherwise the scaled gcd law gives $S\mid3A$. Since $S>3$, it contains $p$, so $p\equiv1\pmod3$. The reading $B$ then agrees with $k+1$ modulo three. Thus [$3\mid J$](OPQuinClass.lean).

**The factor between consecutive squares.** Write $J=3h$, $x=p^h$ and $C=x^2-x+1$. The [two halves](OPSpanSplit.lean) give
$$
B=V(p^J+1)=V(x+1)C,\qquad V=\sigma(p^{J-1}).
$$
Since $x>1$, [$(x-1)^2<C<x^2$](OPQuinGap.lean). The factor $C$ is odd, divides $m$ and cannot be a square. It must [share a prime](OPQuinShared.lean) with $m/C$. Otherwise the two divisor readings multiply, giving $\sigma(C)$ odd and forcing $C$ to be a square.

Every common prime of $C$ and $x+1$ divides three, but [$3\nmid C$](OPQuinMiss.lean) because $x\equiv1\pmod3$. A prime of $V$ divides $p^J-1$ and cannot divide the odd factor $C$ of $p^J+1$. The [shared prime](OPQuinPart.lean) must therefore divide the multiplier. As $C=(x-1)x+1$, the [three-term comparison](OPQuinForce.lean) puts that prime in class one modulo three. Thus in this case too it divides $F$.

The second step can be exercised separately. Take $p=13$, $J=3$, $U=B/2=201117$ and $m=U^2$. We have $2m=UB$ and $C=157$ is a prime divisor of $U$. This tests the forced prime in the multiplier independently of $\sigma(m)=UA$.

**Consequence for all dividing powers.** In particular [fifteen is excluded](OPQuinExclude.lean). Sixteen is divisible by four. The [norm test at four](OPQuinLimitPrime.lean) proves seventeen prime, so the earlier composite multiplier result excludes it. Therefore [$v\ge18$](OPQuinLimitMultiplier.lean). Keeping the full reading of each dividing prime power $Q>1$ gives
$$
\boxed{9Q^2 < 9Q\,\sigma(Q)\le n.}
$$
The [full sum bound and strict square bound](OPQuinLimit.lean) are necessary. At $n=6525$, $Q=25$ passes the square comparison but fails the full sum comparison. We examine eighteen next.

## Why eighteen fails

For a full prime power $A=p^k$ put $B=\sigma(A)$ and $L=k+1$. The [two equations at eighteen](OPOctBoundMiss.lean) would give
$$
m=9B,\qquad \sigma(m)=18A.
$$
Each equation can hold separately. When $A=13$ and $m=17\cdot9$, the sum is $234=18A$, but $9B=126$. When $A=13^2$ and $m=9\cdot183$, the first equation holds, but $\sigma(m)=2480\ne3042$.

### The only possible exceptional powers

Three divides $m$ and $p$ misses $m$. The odd reading $B$ gives [odd $L$](OPOctBackStart.lean). Write $m=s^jR$, with $s$ the prime of odd exponent, $s\equiv1\pmod4$, $s\nmid R$ and $R$ a square. Thus $9\mid R$. Each nonunit full prime power of $R$ has odd reading greater than nine dividing $9A$, so $p$ divides each reading. The [odd returns](OPOctBackReturn.lean) of the bases, including three, give an odd return of $s^j$ modulo $p$ by $s^jR=9B$ and $B\equiv1\pmod p$.

Write $j=2i+1$. The factor $s^{i+1}+1$ of $\sigma(s^j)$ misses $p$, so it divides eighteen. Since $s\ge5$, the [only possibilities](OPOctBackSpecial.lean) are six and eighteen with $i=0$. Cancelling that factor gives [two cases](OPOctBack.lean).

| $s$ | Input | Reading |
|---|---|---|
| $5$ | $5R=9B$ | $\sigma(R)=3A$ |
| $17$ | $17R=9B$ | $\sigma(R)=A$ |

### The full power of three fixes the length

Let $3^a$ be the full power of three in $R$. Its reading misses three, so it [divides $A$](OPOctLengthRoot.lean) in either case. At $a=2$ this reading is thirteen. It would inherit the return of $p$ at length $L$ modulo $s$, since $s\mid B$ and $p^L-1=(p-1)B$. Yet [$13^2+1=10\cdot17$](OPOctLengthValue.lean) is divisible by both possible values of $s$. The square of thirteen cannot return to one at an odd length.

This gives $a\ge4$ and hence $9\mid B$. An odd number of alternating terms would sum to one modulo three, so $p\equiv1\pmod3$. At $a=4$ the reading [$121=11^2$](OPOctLengthShort.lean) would force eleven to be a power of $p$, again impossible. Thus $a\ge6$ and $81\mid B$. The [length comparison](OPOctLength.lean) in the unit class gives $81\mid L$. We use only $L\ge25$ and $p\ge5$ in the final growth comparison.

### Returning at three times that length

The reading at length $3L$ contains $3B$ because $p\equiv1\pmod3$. Multiplying by $p-1$ supplies a second three, giving [$9B\mid p^{3L}-1$](OPOctBoundReturn.lean). Consequently any odd square $C\mid m$ with $\sigma(C)\mid A$ satisfies $C\mid(3L)^2$ by the [square comparison](OPStairSquare.lean). The [growth bound](OPSeptGrowth.lean) gives $4pC^2<A$.

- At $s=17$ take $C=R$. Then $A\le B=17R/9\le4pR^2$.
- At $s=5$, [remove the full power supplying three](OPTriTake.lean). It is $q^2$, with $q\ne3$, $R=q^2C$, $9\mid C$ and $V=\sigma(C)\mid A$. Now $9A\le5R$ gives $A\le R$ and $3A\le2R$. Since $\sigma(q^2)V=3A$, the [remaining sum](OPOctBoundResidual.lean) satisfies $V\le2C$. From $q^2\mid3B$ the [gap comparison](OPOctBoundFive.lean) gives $q^2\le2pV$. Hence $A\le q^2C\le4pC^2$.

Both cases [contradict the same strict bound](OPOctBound.lean). Nineteen is prime, since any nonunit factor would have a prime divisor at least five and a proper split would reach twenty-five. Twenty contains four. Thus the [multiplier reaches twenty-one](OPOctLimitMultiplier.lean). Comparing the whole divisor reading with that of any nonunit dividing prime power $Q$ gives the [necessary condition](OPOctLimit.lean)
$$
\boxed{21Q^2<21Q\,\sigma(Q)\le 2n.}
$$
For $Q=25$, $n=6975$ passes the previous bound and the new strict square comparison, but fails the full reading comparison. The case $v=21$ survives the prime class test because $7\equiv1\pmod3$.

## Why the multiplier reaches twenty-five

Write $n=Am$ with $A=p^k>1$ a full prime power. Put $B=\sigma(A)$. In a solution the same $v$ must satisfy $\sigma(m)=vA$ and $2m=vB$.

### Twenty-one and its odd multiples

Suppose $v=21U$ with $U$ odd, $3\nmid U$ and no prime of $U$ congruent to one modulo three. This includes $U=1$. Then $\sigma(m)$ is odd, so $m$ is a square. Since $3\mid m$, we have $9\mid m$ and $3\mid B$.

A [prime power supplying three](OPClassSevenSource.lean) has base $q\equiv1\pmod3$ and a length divisible by three. Its shorter reading $q^2+q+1>21$ divides $21UA$, so it shares a prime with $UA$. Every prime of the shorter reading is three or one modulo three. None divides $U$. Hence $p$ divides it, and $p\ne3$ since $p\nmid m$. Now $p\equiv1\pmod3$, and the [half length](OPClassSevenHalf.lean) satisfies $(k+1)/2=3h$.

At $x=p^h$ the [prime shared](OPQuinForce.lean) by $x^2-x+1$ and $v$ in class one modulo three must be seven. Return to the [full power of three](OPClassSevenLength.lean).

- If $27\mid m$, then $9\mid B$. The length law gives $9\mid k+1$, hence $3\mid h$. Since $7\mid m$ and $p\nmid m$, we get $p^6\equiv1\pmod7$ and $x^2\equiv1\pmod7$.
- Otherwise nine is the full power. Thus $13=\sigma(9)$ divides $21UA$. The restrictions on $U$ force $p=13$, so again $x^2\equiv1\pmod7$.

But $7\mid x^2-x+1$ would then give $x\equiv2\pmod7$, [incompatible](OPClassSevenContradiction.lean) with $x^2\equiv1\pmod7$. This [excludes the whole family](OPClassSeven.lean).

### Twenty-two

Now $m=11B=s^{2i+1}R$ with $s$ prime, $s\equiv1\pmod4$, $s\nmid R$ and $R$ a square. Thus $11\mid R$. Each nonunit full prime power in $R$ has an odd [reading greater than twelve](OPClassElevenBlock.lean) dividing $11A$. Thus $p$ divides each such reading and its base returns to one modulo $p$ at an odd length. This applies to eleven itself. Since $B\equiv1\pmod p$, the [quotient $11B/R$](OPClassElevenBack.lean) inherits an odd return. Hence $p\nmid s^{i+1}+1$. This even factor of $\sigma(s^{2i+1})$ must divide $22$. It exceeds two, forcing [$s^{i+1}=21=3\cdot7$](OPClassElevenHalf.lean), impossible for a prime power.

With [twenty-two excluded](OPClassEleven.lean), primality rules out twenty-three and $4\mid24$ rules out twenty-four. Thus [$v\ge25$](OPClassLimitMultiplier.lean). From $2n=vA\sigma(A)$, every [dividing prime power](OPClassLimit.lean) $Q>1$ satisfies
$$
\boxed{25Q^2<25Q\,\sigma(Q)\le2n.}
$$
This necessary condition leaves existence open.

## Why the multiplier exceeds twenty-five

Let $n=p^k m$ be odd and perfect, with $k>0$ and $p\nmid m$. As above, write $A=p^k$, $B=\sigma(A)$, $L=k+1$. The two readings are
$$
\sigma(m)=vA,\qquad 2m=vB.
$$
The two parts of the argument ask different questions about the same length $L$.

**Which lengths can a square multiplier supply?** Suppose $v=F^2$ with $F$ prime and $F\equiv1\pmod4$. Then $\sigma(m)$ is odd, so $m$ is a square. The reading $B$ is even with exactly one factor of two. Thus $p\equiv1\pmod4$ and $L=2J$ for $J$ odd.

We have $F\mid m$. If $F^2$ were its full power, $1+F+F^2$ would divide $F^2A$. It misses $F$ and hence is a power of $p$. Its class is three modulo four, impossible. Thus [$F^4\mid m$](OPFifthLengthRoot.lean), giving $F^2\mid B$. The reading of the full $F$ power in $m$ is itself a power of $p$. Its predecessor contains exactly one $F$. Since $p^L=1+(p-1)B$, this reading returns to one at length $L$ modulo $F^2$. The [return order](OPFifthLengthOrder.lean) forces $F\mid L$, hence [$F\mid J$](OPFifthLength.lean).

**What does a factor five in the length require?** Now take *any* odd $v$ and suppose $5\mid L$. Again $m$ is square and $L=2J$ with $J$ odd. Write $J=5r$, put $x=p^r$ and $a=x^2$. The [shorter divisor reading](OPFifthRead.lean) gives
$$
B=\sigma(p^{2r-1})H,\qquad
H=1+a+a^2+a^3+a^4=D_+D_-,\qquad
D_\pm=x^4\pm x^3+x^2\pm x+1.
$$
The [two factors](OPFifthSigns.lean) have no common odd prime. A common odd prime would divide both $x+x^3$ and $1+x(x+x^3)$. Each factor is a nonsquare. For odd $x\ge5$ put $h=x^2+(x-1)/2$ and $t=2x^2-x$. The [positive sign](OPFifthPlusGap.lean) and [negative sign](OPFifthMinus.lean) give
$$
h^2<D_+<(h+1)^2,\qquad t^2<4D_-<(t+1)^2.
$$
The lower endpoint matters. At $x=3$ the positive sign gives $121$.

As $m=v(\sigma(p^{2r-1})/2)D_+D_-$ is square, each nonsquare factor [shares an odd prime](OPFifthShare.lean) with $v(\sigma(p^{2r-1})/2)$. These primes differ, so choose one $q\ne5$. If $q$ divided the shorter reading, then $a\equiv1\pmod q$, giving $H\equiv5\pmod q$. Thus $q\mid v$. The [identity](OPFifthTurn.lean) $(a-1)H+1=a^5$ gives a return at five, and a return at one would again give $q=5$. The [period comparison](OPFifthClass.lean) gives $q\equiv1\pmod5$. This proves the [necessary condition](OPFifthObstruction.lean) for every odd multiplier at such a length.

At $v=25$ the first argument forces $5\mid J$. The second requires a prime of $25$ different from five. This [excludes twenty-five](OPFifthExclude.lean). Combined with the earlier bound, every common multiplier [is at least twenty-six](OPFifthExclude.lean). Every [dividing prime power](OPFifthLimit.lean) $Q>1$, including a shorter one, therefore satisfies
$$
\boxed{26Q^2<26Q\,\sigma(Q)\le2n.}
$$
For example $n=9725$ and $Q=25$ pass the previous sum comparison and the new square comparison, yet $26\cdot25\cdot31=20150>19450$. The stronger test still leaves the existence question open.

## When the multiplier contains five

The [previous argument](#why-the-multiplier-exceeds-twenty-five) started with a factor five in $k+1$. We can start instead with **any odd multiplier $v$ divisible by five**. Keep $n=p^k m$, $p\nmid m$, $k>0$, $B=\sigma(p^k)$ and the two equations $\sigma(m)=vp^k$, $2m=vB$.

Write $H$ for the exact exponent of five in $v$. The [two possible outcomes](OPFiveSixth.lean) are

- a prime $r\mid v$ with $r\equiv1\pmod5$, or
- $5^6=15625$ divides both $v$ and $m$, $p\equiv1\pmod5$, and the exponent of five in $m$ is also $H$. This exponent is even and $H+1$ is divisible by neither three nor five.

In particular if $H$ is odd, $3\mid H+1$ or $5\mid H+1$, the [first outcome is necessary](OPFiveFamily.lean). This excludes every odd $v$ with $5\mid v$ and $5^6\nmid v$ that has no prime factor in the required class. It leaves open which of the other multipliers can satisfy both equations.

### Which reading supplies the five

As $\sigma(m)$ is odd, $m$ is square. A full power $s^j$ of $m$ supplies five in its reading. The even exponent forces $s\equiv1\pmod5$ and $5\mid j+1$. Thus $\sigma(s^4)$ divides $\sigma(m)$. This shorter reading exceeds five and contains exactly one five. Any prime of its quotient by five is [one modulo five](OPFiveSupply.lean). If it misses $v$, it must equal $p$.

The first equation alone permits this. Take $m=11^4$. Then $\sigma(m)=16105=5\cdot3221$ where $3221$ is prime. The second equation would require $29282=5\cdot3222$, which fails.

Now suppose that the multiplier has no prime divisor in this class. If $5\mid B$, then $p\equiv1\pmod5$ forces $5\mid k+1$. The two nonsquare factors from the fivefold return would give exactly the missing prime in $v$. So $5\nmid B$. In $vB=2m$ both $B$ and two miss five. The [product tallies](OPFiveTally.lean) give [the same exponent](OPFiveBalance.lean) on $v$ and $m$. It is positive and even since $m$ is square.

### Return to the full power of five

The reading $\sigma(5^H)$ divides $vp^k$. Also $p\equiv1\pmod4$, since $B$ is even with just one two.

- If $3\mid H+1$, the shorter reading [$\sigma(5^2)=31$](OPFiveThirtyRead.lean) divides $\sigma(5^H)$. It also equals $\sigma(2^4)$, which gives a prime test using the fivefold comparison. As $31\equiv3\pmod4$, [it divides $v$](OPFiveThirty.lean).
- If $5\mid H+1$, the shorter reading $\sigma(5^4)$ contains [eleven](OPFiveElevenRead.lean). Indeed $5\equiv4^2\pmod{11}$, so $5^5\equiv4^{10}\equiv1\pmod{11}$, and eleven misses $5-1$. Again [it divides $v$](OPFiveEleven.lean) since eleven is three modulo four.

Both primes are one modulo five. These two exclusions remove $H=2$ and $H=4$ and apply again at every multiple of the corresponding reading length.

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

## Why every prime cube lies below the endpoint

The preceding cycle exclusion also gives a sharper [necessary condition](OPPrimeBelow.lean#L18) for odd perfection,
$$
\boxed{p^3<n\quad\text{for every prime divisor }p\text{ of }n.}
$$
The repeated case follows from $p^4<n$. Suppose $p$ occurs once. As before write $n=pm$, $\sigma(m)=pv$, $(p+1)v=2m$. Since $v$ divides the odd count $m$, it is odd. The full power $A=r^k$ supplying $p$ in the scan of $m$ satisfies
$$
B=\sigma(A)=pj,\qquad v=ji,\qquad A\mid(p+1)v.
$$
Here $B,j,i$ are all odd. We need the [stronger comparison](OPDonorTriple.lean#L18) $3A\le jv$ unless $j=1$ and $A=v$.

If $r$ misses $p+1$, then $A\mid v$. The odd multiple $jv$ of $A$ either equals $A$ or contains [at least three copies](OPOddMultiple.lean#L18). Equality implies $A=v$ and $j=1$.

If $r\mid p+1$, put $L=r-1$. The [difference](OPDonorDifference.lean#L17)
$$
G=Lv-i=(Lj-1)i
$$
is positive and divisible by $A$ since $L(p+1)v=rAi+G$. It is odd, and $G<Lv\le jv$ because $r\mid j+1$. The remaining question is whether $G=A$.

### The same length cannot return both signs

[Suppose $G=A$](OPDonorUnequal.lean#L20). Then $F=Lj-1$ divides $A=r^k$, so $F$ is itself a power of $r$. Take a prime $s$ of $j$ using $j\ge L\ge2$. It is odd. Since $s\mid B$, the geometric identity gives $r^{k+1}\equiv1\pmod s$. Therefore $F^{k+1}\equiv1\pmod s$. But $F\equiv-1\pmod s$, forcing $k+1$ even. The sum $B$ consists of $k+1$ odd terms and is odd. This rules out equality. Thus $3A\le G<jv$.

The need to read the parity of $B$ can be checked locally. With $A=3^3$, $B=40$, $j=5$, $i=3$ the difference equals $27=A$. This example tests the difference alone and does not give a prime $p=B/j$. In the odd case $A=81$, $B=121$, $j=11$, $v=297$, one finds $G=7A$.

### Returning to the full count

In the exceptional case $j=1$, $A=v$, the complementary scan gives the [excluded cycle](OPPrimeStrict.lean#L19). In every remaining case the [geometric comparison](OPOddMultiple.lean#L35) gives $2pj=2B<3A\le jv$. [Cancelling $j$](OPDonorDouble.lean#L18) gives $2p<v$. Hence $2p^2<pv<(p+1)v=2m$, so [the complement exceeds $p^2$](OPSingleCube.lean#L18). Multiplying by $p$ gives the claimed bound. Whether any odd endpoint meets all the necessary conditions remains open.

## Three exact carries exclude the cycle for either parity

The [new cycle exclusion](OPCarryCycle.lean#L18) uses
$$
A=r^k,\qquad \sigma(A)=p,\qquad \sigma(C)=A,\qquad 2C=p+1
$$
with $r,p$ prime and $r$ odd. It places **no parity condition on $C$**. It also needs only [one exact contribution](OPCycleDonor.lean) from $C$. The broader question of an odd perfect count remains open because the reduction to this cycle requires additional size or equality conditions.

The earlier [two return laws](#the-two-return-laws) give an exact integer at each index. For a start $t$ and its orbit of remainders, [write](OPOrbitCarry.lean#L18)
$$
2R_i(t)+z=R_{i+1}(t)+R_{i+g}(t)+z d_i(t).
$$
Both sums of two remainders are below $2z$ and they agree modulo $z$. Thus [the carry](OPCarry.lean#L22) is one of $0,1,2$. Recording that integer retains exactly what is needed to compare two starts. If the two carries agree, the multiples of $z$ cancel, leaving [the equality](OPCarryLift.lean#L31) $2D_i=D_{i+1}+D_{i+g}$ for the offsets $D_i=z+R_i(t)-R_i(u)$.

If $z>3^a$, [two starts](OPCarryMatch.lean#L32) agree on the carries throughout a period. Repetition and propagation from a maximum give $D_0=D_1$. The earlier cancellation at two distinct starts then forces $r\equiv1\pmod z$. Hence [the sharper bound](OPCarryBound.lean#L40) is $z\le3^a$ whenever $r$ misses the unit modulo $z$. The argument needs both return laws. It uses no estimate of how often a digit appears.

Apply this to the exact contribution $\sigma(q^j)=r$ and the larger repeated base $z$ of the same length with $\sigma(z^j)=r^a$. If $q$ were odd, the [combined bounds](OPCarryDonor.lean#L18) would give
$$
3^a\le q^a\le z\le3^a .
$$
This would make the prime $z>q\ge3$ a positive power of three. Thus $q=2$.

But the exact contribution from two gives [$4\mid r+1$](OPCarryEven.lean#L18) since $j>0$. The reading $p$ is odd because $p+1=2C$, so the scan of the odd base $r$ has even exponent $k$. The two-term sum [$r+1$ divides $p-1$](OPEvenReturn.lean#L18). Also $2\mid C$ since $q\mid C$, giving $4\mid p+1$. The two divisibilities [would force four to divide two](OPCarryParity.lean#L19).

## Excluding the threefold return

For every prime $p$ dividing an odd perfect count $n$, the [new comparison](OPMixedCube.lean#L19) gives
$$
\boxed{5p^3<3n.}
$$

When $p$ occurs once, keep $n=pm$, $2X=p+1$, $m=Xv$, $\sigma(m)=pv$, $A=r^k$, $\sigma(A)=pj$ and $j\mid v$ from above. The [refined comparison](OPMixedFive.lean#L38) gives $5A\le jv$ except when $j=1$ and either $v=A$ or $v=3A$.

- If $r\mid p+1$, the odd count $j$ satisfies $r\mid j+1$, so $2r\le j+1$. The [same odd difference](OPMixedGap.lean) now gives $6A\le 2G<2(r-1)v\le jv$.
- Otherwise $A\mid v$. The prime $r$ misses $\sigma(A)$, so $j$ and $A$ are coprime. If $j>1$, then $v=A$ would force the nonunit $j$ to divide both $A$ and $\sigma(A)$. Thus $v\ge3A$ by oddness and $jv\ge2v\ge6A$. For $j=1$ the only positive odd multiples of $A$ below $5A$ are $A$ and $3A$.

The first exception gives the preceding cycle. In the second, the same complementary reading would give
$$
\sigma(A)=p,\qquad 2X=p+1,\qquad C=3X,\qquad \sigma(C)=3A.
$$
Here $C$ is odd. Also $r\ne3$, since $A$ is the full power of $r$ removed from $m$ and $3\mid C$. The [threefold return](OPMixedCycle.lean#L19) is impossible for the following reasons.

### Which power supplies three

The [split of the scan](OPMixedSplit.lean#L19) forces $C=q^2R$, with $q\ne3$ prime, $q\nmid R$, $3\mid R$, and
$$
q^2+q+1=3r^a,\qquad a>0,\qquad \sigma(R)\mid A.
$$
Thus $q$ has order three modulo $r$. Since $X\equiv1\pmod r$, the remaining product satisfies $R\equiv3q\pmod r$. All its prime powers read powers of the same $r$. Sharing that prime matters. At $441=7^2\cdot3^2$ the two sums are $3\cdot19$ and $13$.

Call the exponent of a full prime power plus one its length. If length three were missing from $R$, the return laws for $R$ and its base three would give a return of $q$ with exponent prime to three. This [forces a full square](OPRepeatMixedThird.lean#L19) $z^2$ in $R$. A parallel [comparison for other lengths](OPRepeatMixed.lean#L18) forces any other length to occur at two different bases. In particular, a full power with sum exactly $r$ [must have length three](OPMixedOnly.lean#L18). Otherwise the larger base at that length would have both return laws, and the carry bound would force the smaller base to be two.

### Why the square contributes exactly one copy

The [power of three in the remainder](OPThirdLarge.lean#L19) and the order of $q$ give $r>9$. Write $\sigma(z^2)=r^b$. The square divides $3X$, so $z\mid X$ even when $z=3$. This supplies the second return law. If $b\ge2$, then $r\le z$ and the [size comparison](OPThirdSize.lean) and [carry bound](OPThirdCarry.lean#L18) force $3^b\le z\le3^b$, impossible for a prime. Thus $\sigma(z^2)=r$. The base is unique because $z^2+z+1$ increases strictly.

The [mixed square](OPMixedHigh.lean#L18) has $q>z$ and $q\ge r$ by the common length. Hence $q^2+q+1>3r$ and $r^2\mid q^2+q+1$. Its return of length three now holds modulo $r^2$. Every other power left after removing $z^2$ from $R$ also has its sum divisible by $r^2$. The [remaining product](OPMixedBlock.lean#L18) therefore returns to one modulo $r^2$ at an exponent prime to $r$.

### Comparing the correction modulo the square

The first scan gives $2(X-1)\equiv r\pmod{r^2}$. If $z\ne3$, write $X=z^2M$. The factor $M$ retains a return at an exponent prime to $r$, since the factor three being removed also has such a return. The [single exact contribution test](OPWeightMiss.lean) excludes this possibility. If $z=3$, the factor left in $X$ is a single three. Now $3^3=1+2r$ and the [correction for a single three](OPMixedSingle.lean#L18) contradicts the same first scan. This [closes both cases](OPMixedFinish.lean#L19).

For example, $A=7^4$ gives the prime $\sigma(A)=2801$ and $X=1401$. Taking $v=3A$ would fail the desired comparison $10p<3v$. The actual second scan gives $\sigma(3X)=6084$, whereas $3A=7203$.

With both [exceptions removed](OPMixedClose.lean#L18), we have $10pj<15A\le3jv$, hence [$10p<3v$](OPMixedStrict.lean#L20). It follows that $10p^2<3(p+1)v=6m$. Multiplying by $p$ gives $5p^3<3n$. If $p$ occurs at least twice, [the square of the dividing power](OPPowerHistory.lean#L19) gives $p^4<n$. Hence $5p^3\le3p^4<3n$. This is a necessary condition for odd perfection. It leaves the existence question open.

## Twice every prime cube

The [new comparison](OPSixCube.lean#L19) gives $2p^3<n$ for every prime divisor $p$ of a positive odd perfect count $n$. If $p$ occurs at least twice, $p^4<n$ already suffices. For a single occurrence write $n=pm$, $2X=p+1$, $\sigma(m)=pv$ and $m=Xv$. Take a full power $A=r^k$ in $m$ with $\sigma(A)=pj$ and $j\mid v$ as above. The new target is $4p<v$.

The [split](OPSixSplit.lean#L18) gives $6A\le jv$ unless $j=1$ and $A\mid v$.

- If $r\mid p+1$, the [difference](OPSixGap.lean#L18) $(r-1)v-v/j$ is an odd multiple of $A$ larger than $A$. So $(r-1)v\ge 3A$. The same scan forces $j\ge 2(r-1)$.
- Otherwise cancellation gives $A\mid v$. If $j>1$, equality $v=A$ would make $j$ divide both $A$ and its divisor sum. Thus $v\ge 3A$ and $jv\ge 2v$.

When $6A\le jv$, the geometric reading $2pj<3A$ gives $4p<v$. In the exceptional branch $j=1$, the preceding two exclusions remove $v=A$ and $v=3A$. The only remaining multiple below $6A$ is $v=5A$.

In this case $m=5AX$, so the second scan has $\sigma(5X)=5A$. The [period of five](OPFiveException.lean#L21) forces $r\equiv1\pmod 5$. The fourth-power reading also excludes $r=3$. Therefore $r\ge5$ and the [sharper geometric comparison](OPFiveLarge.lean) gives $4p<5A=v$. This argument allows the fivefold case to remain possible.

The [strict comparison](OPSixStrict.lean#L20) now gives $4p^2<(p+1)v=2m$, hence $2p^3<n$. For a check on why the second scan matters, take $A=9$ and $p=13$. Then $4p>5A$, but $X=7$ gives $\sigma(5X)=48\ne45$.

### Excluding the fivefold return

The [fivefold exclusion](OPQuintCycle.lean) resolves the remaining case of this comparison. For odd primes $p,r$ with $r\ne5$, take $A=r^k$, $\sigma(A)=p$, $2X=p+1$ and $5X$ odd. Suppose $\sigma(5X)=5A$. The [split](OPQuintSplit.lean) gives $5X=q^4 R$, $5\mid R$, $\sigma(q^4)=5r^a$ with $a>0$, and $\sigma(R)\mid A$.

Any full power of $R$ reading exactly $r$ [has length five](OPQuintLength.lean). Its [correction modulo $r^2$](OPQuintExact.lean) contradicts $2(X-1)\equiv r\pmod{r^2}$. In the absence of such a power, [$R$ and $5$ return to one](OPQuintPeriod.lean) modulo $r^2$ at exponents prime to $r$, and [so does $R/5$](OPMixedFree.lean). For $a\ge 2$ this [forces $X\equiv1\pmod{r^2}$](OPQuintFree.lean). For $a=1$ the [same comparison](OPQuintMixed.lean) gives $1\equiv8(q-1)\pmod r$, impossible since [$8(q-1)<r$](OPQuintLow.lean) and this positive even count cannot equal one.

In the branch with $j=1$ and $A\mid v$, the second scan runs on $m/A$. At $v=5A$ this is $5X$, already free of $r$ because $A$ was the full power in $m$. Hence $r\ne 5$. The exclusions of $A$, $3A$ and $5A$ give [$7A\le v$](OPQuintMin.lean) by oddness. The other branches remain possible.

## Three times every prime cube

Every prime divisor $p$ of a positive odd perfect count $n$ [satisfies](OPSevenCube.lean)
$$
\boxed{3p^3<n.}
$$
For a single occurrence retain $n=pm$, $(p+1)v=2m$, $A=r^k$, $\sigma(A)=pj$ and $j\mid v$. It suffices to show $6p<v$.

The [split](OPSevenSplit.lean) gives $9A\le jv$ unless $j=1$ and $A\mid v$.

- If $r\nmid p+1$, cancellation gives $A\mid v$. For $j>1$, both $j$ and $v/A$ are odd and greater than one, since $v=A$ would make $j$ divide both $A$ and $\sigma(A)$.
- If $r\mid p+1$, write $L=r-1$, $v=ji$. The [gap](OPSevenGap.lean) $G=Lv-i$ is an odd multiple of $A$ greater than $A$. Since $r\mid j+1$ and $j$ is odd, [either $j\ge3L$ or $j+1=2r$](OPSevenBack.lean). In the first case $jv\ge3Lv\ge9A$. In the second, $r=3$ would force five to divide an odd reading of a power of three, so [$r\ge5$ and $j\ge9$](OPSevenSmall.lean). The [factorization](OPSevenFactor.lean) $G=(j-2)ri$ gives $A\mid ri$ because $j-2=2r-3$ is prime to $r$. Hence $A\le ri\le v$.

In the [unit case](OPSevenUnit.lean), $v\ge7A$ by the fivefold exclusion. Above equality, oddness gives $v\ge9A$. Whenever $9A\le jv$, the [geometric comparison](OPSevenCompare.lean) gives $6pj<9A\le jv$.

When $j=1$ and $v=7A$, put $2X=p+1$. The complement $7X$ has reading $7A$. The full power of seven in $7X$ has a divisor sum prime to seven, so this sum divides $A$. The [pure reading excludes three and five](OPSevenBase.lean) as bases of $A$, giving $r\ge7$ and $6p<7A=v$. For example, taking $A=9$, $p=13$ and $X=7$ would give $6p>7A$. The second scan fails since $\sigma(49)=57\ne63$.

Thus [$6p<v$](OPSevenStrict.lean) gives [$3p^2<m$](OPSevenSingle.lean). For repeated primes $3p^3\le p^4<n$ already. The next step examines equality at $v=7A$.

### Excluding the sevenfold return

Suppose $j=1$ and $v=7A$. Then $\sigma(A)=p$, $2X=p+1$ and $\sigma(7X)=7A$. Since $7X=m/A$ is free of $r$, the preceding bound $r\ge7$ gives $r>7$. The [full power supplying seven](OPHeptDonor.lean) gives
$$
7X=q^{E-1}R,\qquad \sigma(q^{E-1})=7r^a,\qquad a>0,\qquad 7\mid R,\qquad \sigma(R)\mid A.
$$
Here $R$ is a square and $q$ is a [prime at least seven](OPHeptLower.lean) distinct from seven. There are [two possible lengths](OPHeptDonorLength.lean). If $q\equiv1\pmod7$ the length is seven. Otherwise the [odd return](OPHeptDonorTurn.lean) gives length three. In each case the shorter sum already contains both seven and $r$, so the [length comparison](OPDonorThreeLength.lean) rules out a longer multiple.

The [first scan](OPCycleCoefficient.lean) gives $2(X-1)\equiv r\pmod{r^2}$. A full power of $R$ with sum exactly $r$ [must have length $E$](OPHeptLength.lean). It would be unique and [force $a\ge2$](OPHeptHigh.lean). All other blocks would then return to one modulo $r^2$ at exponents prime to $r$. For a base other than seven the [single contribution test](OPHeptFinish.lean) contradicts the first scan. At seven, removing one copy leaves exponent $E-2$ in $X$. The [correction](OPHeptSingle.lean) gives $E\equiv12(E-2)\pmod r$, impossible since both sides are below $r$ and have opposite parity.

With [no such power](OPHeptExact.lean), $R$ and seven, hence $R/7$, return to one modulo $r^2$ at exponents prime to $r$. If $a\ge2$, so does $q$, forcing [$X\equiv1\pmod{r^2}$](OPFreeEqual.lean). Thus $a=1$. Since $X\equiv1$ and $q^E\equiv1$ modulo $r$, we have $R/7\equiv q\pmod r$. The return of $R/7$ lifts $(R/7)^E\equiv1$ to modulus $r^2$. Comparing $X^E$ with $(q^E)^{E-1}$ using $q^E=1+7r(q-1)$ gives the [common correction](OPHeptReturn.lean)
$$
E\equiv14(E-1)(q-1)\pmod r.
$$

- At [length seven](OPHeptLong.lean), $1\equiv12(q-1)\pmod r$. The right side is positive, even and [below $r$](OPHeptLow.lean).
- At [length three](OPHeptDonorShort.lean), substitute $3\equiv28(q-1)\pmod r$ into $7r=(q-1)(q+2)+3$. Since $r\nmid q-1$, this gives [$r\mid q+30$](OPHeptDonorCorrection.lean). Now $r\ge q+1$, so $q+30<5r$. Neither two nor three divides $q+30$, forcing $q+30=r$. The order of $q$ modulo $r$ gives $r\equiv1\pmod3$. Then $q\equiv1\pmod3$ and $3\mid q^2+q+1=7r$, a contradiction.

This [excludes the sevenfold return](OPHeptCycle.lean). For $j=1$ we have [$A\mid v$](OPNineUnit.lean), so oddness now gives [$9A\le v$](OPHeptMin.lean).

## Seven times every prime cube

Every prime divisor $p$ of a positive odd perfect count $n$ [satisfies](OPNineFinish.lean)
$$
\boxed{7p^3<2n.}
$$
For a single occurrence keep $n=pm$, $m=Xv$, $\sigma(A)=pj$ and $j\mid v$. The [earlier split](OPSevenSplit.lean) and the sevenfold exclusion give $9A\le jv$. At $r=3$ we need $11A\le jv$.

- For $j=1$, $v=9A$ would put three in $m/A=9X$. The [next odd multiple](OPNineMore.lean) is $11A$.
- For $j>1$ with $3\mid p+1$, we have $3\mid j+1$. The even multiple six would put [five in the odd reading of a power of three](OPSevenSmall.lean). Thus [$j\ge8$](OPNineGapBack.lean). The [gap](OPNineGapScan.lean) gives $2v\ge3A$.
- Otherwise $j>1$ and $A\mid v$. Since $3\nmid\sigma(A)$, the odd $j$ is at least four and $v\ne A$. Thus $v\ge3A$. In both nonunit cases [$jv\ge12A$](OPNineGap.lean).

For $r\ge5$ the geometric reading gives $8pj<10A$. For $r=3$ it gives $8pj<12A$. [Removing one copy](OPNineCompare.lean) using $A\le pj$ gives $7pj<jv$ in either case. Thus [$7p<v$](OPNineStrict.lean) gives [$7p^2<(p+1)v=2m$](OPNineFinishSingle.lean). For a repeated prime, the [dividing power bound](OPThreePowers.lean) gives $7p^3\le3p^4<2n$. This necessary condition leaves the existence of odd perfect counts open.

### Excluding the ninefold return

In the case $j=1$, suppose $v=9A$ with $A=r^k$ and $r\ne3$. The [two scans](OPTriCycle.lean) have
$$
\sigma(A)=p,\qquad 2X=p+1,\qquad \sigma(9X)=9A.
$$
Again $2(X-1)\equiv r\pmod{r^2}$, so $X$ returns to one modulo $r$ but fails to do so modulo $r^2$. Call a factor free here if some power of it with exponent prime to $r$ returns to one modulo $r^2$. Products and exact quotients of free factors are free. If $X$ were free, the [lifting comparison](OPFreeEqual.lean) would force $X\equiv1\pmod{r^2}$.

Each [full prime power supplying three](OPTriDonor.lean) is a square $q^2$ with $q\equiv1\pmod3$ and reading $3r^a$, $a>0$. Indeed, the sum of length three contains exactly one three and already contains $r$. A [longer multiple](OPTriLength.lean) of this length would require another prime. Removing [two distinct squares](OPTriSplit.lean) gives
$$
9X=q^2y^2R,\qquad R=9V,\qquad \sigma(R)\mid A,\qquad
\sigma(q^2)=3r^a,\qquad \sigma(y^2)=3r^b.
$$
Both mixed squares return at length three modulo $r$, so [$V^3\equiv1\pmod r$](OPTriCube.lean).

1. Suppose a full power in $R$ has sum exactly $r$. Its [length is three](OPTriLengthNine.lean). Any other length would [repeat](OPTriRepeat.lean) at a larger prime base. That base exceeds three and divides $X$, so the return rule from the first scan applies and contradicts the [carry test](OPCarryDonor.lean). The [unique exact square](OPTriRest.lean) forces both mixed readings to contain $r^2$ by the [mixed comparison](OPMixedHigh.lean). Thus both mixed squares are free. If the exact square is nine, removing it leaves $X$ free. At any other base, removing nine leaves just the one exact square among free factors. The [single contribution comparison](OPTriFinish.lean) excludes that case.
2. With no exact reading in $R$, both $R$ and three are free, hence so is $V$. If neither mixed reading contains $r^2$, both equal $3r$, which [forces equal bases](OPTriPair.lean). Otherwise one mixed square is free. For the other, write its base as $q$. The [correction for a single remaining square](OPTriSole.lean) requires
$$
3r=q^2+q+1,\qquad 3\equiv12(q-1)\pmod r.
$$
Since $r\nmid q-1$, substituting the second relation in $3r=(q-1)(q+2)+3$ gives [$r\mid q+14$](OPTriCorrection.lean). Also $3\mid q+14$ because $q\equiv1\pmod3$. But $q\ge4$ gives [$0<q+14\le q^2+q<3r$](OPTriShortMiss.lean).

Together these [exclude the ninefold reading](OPTriNine.lean). The argument uses the return rule only away from three, where a prime dividing $9X$ must divide $X$.

## One square for all pure readings

Write $n=Am$ with $A=p^k$ a full prime power, $k>0$, and let $L=k+1$. The [same multiplier](OPSharePerfect.lean) satisfies

$$
\sigma(m)=v A,\qquad 2m=v\,\sigma(A),\qquad v\ge26,\qquad p\nmid v.
$$

For **every** divisor $C$ of $m$ with $\sigma(C)\mid A$, we get the simultaneous restriction

$$
C\mid(v L)^2.
$$

The [pure reading comparison](OPSharePure.lean) uses the oddness of $p$ and $C$. The reading $\sigma(C)$ is odd because it divides $p^k$, so $C$ is a square. For each full power $q^j$ in $C$, its reading divides $A$. Also $q^j$ divides $v\,\sigma(A)$. If $q^{j-1}$ is already in $v$, the desired divisibility of $q^{j-1}$ by $vL$ follows. Otherwise [split](OPSharePureSplit.lean) $q^{j-1}=g t$ with $g\mid v$ and $qt\mid\sigma(A)$. The geometric sum gives return of $p^L$ to the unit modulo $qt$. The reading of $q^j$ is a power of $p$, and its predecessor contains $q$ exactly once. The earlier order comparison gives $t\mid L$. Thus $q^{j-1}\mid vL$. Since $j$ is even and positive, $j\le2(j-1)$, which suffices for the common square.

For example $p=31$, $k=2$, $m=25\cdot61$ give $\sigma(m)=31\cdot62=2p^2$. The first equation alone allows $C=25$ with $\sigma(C)=31$, yet $25\nmid(2\cdot3)^2$. The second equation fails. This [control](test_examples.py) tests the use of both readings.

### Removing the multiplier

Choose any $t$ with $v\le2^t$. Such a choice exists internally, for example $t=v$. The [descent](OPShareDescent.lean) removes one full power of $m$ at a time. A prime of the nonunit multiplier is supplied by the reading of a full power $Y$. The [split](OPShareDonor.lean) gives
$\sigma(Y)=g p^b$, $\sigma(m/Y)=u p^a$, $gu=v$ and $a+b=k$, with $g>1$. Consequently $u\le2^{t-1}$. Restoring each removed power [preserves the multiplicity](OPShareSource.lean) of a different prime in the remainder.

At the unit multiplier the remaining divisor $C$ has $\sigma(C)=p^i\mid A$. Each removal preserves the bound $\sigma(C)\le2C$ because the removed reading is at least its input. Retaining a removed power with greatest exponent $x$ gives [one joint conclusion](OPShareLimit.lean)

$$
p^i=\sigma(C)\le2C,\qquad C\mid(vL)^2,\qquad
k\le i+t x,\qquad \sigma(q^j)=g p^x
$$

for a full $q^j$ of $m$ with $1<g\mid v$. The exponent $x$ may be zero. These are necessary conditions for an odd perfect count. Whether they conflict for all possible completions remains open.

## A bound at each distinct prime count

Fix a count $k$. [One positive bound $L$](OPIsolateFew.lean) works for **all** odd perfect $n$ with at most $k$ distinct prime divisors. Above that same bound we obtain $k+1$ actual distinct prime rows from the divisor scan. The bound depends on $k$. An odd perfect number, if one exists, may therefore lie below its own bound.

[OPFew](OPTailFew.lean) counts distinct rows. The [complete product](OPTailRows.lean) reads every prime divisor row once, and the [alternative](OPTailCases.lean) either bounds every subfamily by $k$ or exhibits $k+1$ rows. Removing a full power of a prime removes exactly one prime row. No ordering or bound on the set of all primes is assumed.

For a scan with at most $k$ prime rows, suppose every prime dividing $n$ exceeds $t$. Then [the scan satisfies](OPTailSlope.lean)
$$
t\,\sigma(n)\le (t+k)n
$$
with strict inequality when $n>1$. Remove the full power $A$ of the least prime. Its reading gives $t\sigma(A)<(t+1)A$. All remaining primes exceed $t+1$, so the decrease of the available count from $k$ to $k-1$ compensates exactly for the increase of $t$. It follows that if $(B+1)n\le B\sigma(n)$, the [least prime](OPTailPoint.lean) is at most $Bk$. For a perfect count take $B=1$.

### Why the threshold is uniform at fixed count

There is a reason to retain an excess instead of studying the equality alone. The [more general comparison](OPIsolateGap.lean) has
$$
v\sigma(n)=un+g,\qquad u\le B,\qquad 2\mid u,\qquad v>0,\qquad 4\nmid v\sigma(n).
$$
Assume $n$ odd, $Lg<n$, and either $g=0$ or $4\mid u$. [Induction on the prime count](OPIsolateStep.lean) constructs a positive $L=L(k,B)$ for which $n\le L$. Hence $g=0$. In particular, when $4\mid u$ the same $L$ forces $n\le Lg$ even without assuming $Lg<n$.

For zero prime rows the bound is one. At $k+1$ rows the proof first forms
$$
T=B(k+1),\quad H=L(k,BT),\quad I=2H,\quad S=I(B+1),\quad
Y=L(k,BS),\quad L=IT+SY+1.
$$
For $n>1$ the [comparison of coefficients](OPIsolateChoose.lean) yields $(B+1)n\le B\sigma(n)$. Write $n=A m$ for the full power $A$ of the least prime $p\le T$. The remainder has at most $k$ prime rows.

* If $A\le S$, [pass to $m$](OPIsolateSmall.lean) with coefficients $uA,v\sigma(A)$ and the **same** $g$. The inequality $Yg<m$ follows from $Lg<n$. Hence $m\le Y$ and $n\le SY$.
* If $S<A$, the [geometric identity](OPIsolateFactorGap.lean) gives a positive $G$ with
  $$
  pv\sigma(m)=u(p-1)m+G,\qquad AG=(p-1)g+v\sigma(m).
  $$
  Now $4\mid u(p-1)$ and $4\nmid pv\sigma(m)$. The [two terms](OPIsolateHalves.lean) satisfy $I(p-1)g<n$ and $Iv\sigma(m)\le Sm<n$, using $v\sigma(m)\le(B+1)m$. Thus $HG<m$. The preceding comparison at $k,BT$ forces $G=0$, a contradiction.

Taking $B=u=2$, $v=1$, $g=0$ gives the stated bound because $4\nmid 2n$ when $n$ is odd. This proof uses neither the bound on a dividing prime power nor any cubic hypothesis.

## An exact prime sum near the cubic bound

Fix $K$ and a height $h$. The [combined theorem](OPFocusReturn.lean) chooses a threshold before $n$ and $p$. Suppose an odd perfect $n$ above the threshold has a prime divisor $p$ with $n\le Kp^3$. Then $p$ occurs just once, and
$$
n=pAR,\qquad A=r^k,\qquad r\nmid R,\qquad k>h,\qquad k+1\ \text{prime},\qquad \sigma(A)=p
$$
for a prime $r$. The rest of the scan satisfies
$$
\sigma(R)=Au,\qquad 2R=(p+1)u,\qquad 1<u<4K,\qquad 2\nmid u.
$$
In addition $R$ has a divisor $C$ with more than $h$ distinct prime rows and $\sigma(C)$ a power of $r$. For each displayed prime $q$ in $C$, the length $a+1$ of its full power $q^a$ is an odd prime dividing $r-1$. [In particular](OPFocusCube.lean), $r-1$ cannot be a power of two. Different rows may have equal lengths.

### How the two multipliers separate

The [prime power bound](#a-uniform-threshold-for-prime-powers) applied to $p^2$ [rules out a second occurrence](OPFocusBase.lean). Write $m=n/p$. The [same multiplier](OPScaleSingle.lean) appears in $\sigma(m)=pv$ and $2m=(p+1)v$, with $v\le 2Kp$. Select a full power $A=r^k$ supplying $p$ to the scan of $m$. Write $m=AR$, $\sigma(A)=pj$, $i=\sigma(R)$ and $v=ji$.

Set $W=2K$, $J=2W$. [Reading the two factors](OPFocusRead.lean) gives $pj<2v$, $j<J$ and $i=r^x T$ with $r\nmid T$ and $T<J$. If $r\nmid p+1$, then $AT\mid v$. Otherwise $r\le W$ and $AT$ divides the positive difference $(r-1)v-i$. The [linear bound](OPScaleLinear.lean) uses the oddness of $\sigma(A)$ and the exclusion of equality of that difference with $A$. The [weaker bound](OPScaleBound.lean) $j<W(W+1)$ is independent of this last argument.

Choose $Z=h+J^2$ and $H=Z+J+1$. The distinct prime bound forces enough rows of $n$ to survive removing $p$, $r$ and at most $J$ further prime rows of $R$. Each [further removal](OPPureTail.lean) consumes a factor of at least two from $T\le 2^J$. This leaves [a divisor $C$](OPFocusMany.lean) with at least $H$ prime rows and $\sigma(C)=r^y\mid i$. [Each prime row](OPFocusCount.lean) contributes at least one copy of $r$, so
$$
r^H\le r^y\le v\le Wp\le W\sigma(A)<JA.
$$
As $J\le r^J$, this [forces $k>Z$](OPFocusGrowth.lean).

For each proper divisor $x$ of $k+1$, the [shorter sum comparison](OPFocusPrimePower.lean) gives $r^{x-1}\le j<J$. Thus $x\le J$. A nontrivial factorization of $k+1$ would put **both** factors at most $J$, impossible since $J^2\le k$. At [prime length](OPFocusPrime.lean), a prime dividing the sum must either be the length or return to one modulo that length. Since $j$ is smaller than the length, [it is one](OPFocusUnit.lean).

This is the first multiplier. Now $i=v$, and $A$ [divides $v$](OPNineUnit.lean). Write $v=Au$. Cancelling $A$ gives the two remaining equations above. The case $u=1$ would be the [excluded cycle](OPCycleImpossible.lean). The [bound on the remaining multiplier](OPFocusRest.lean) still permits odd $u>1$. The result is necessary under the cubic hypothesis. It does not rule out those multipliers or handle every odd $n$ by itself.

## A large prime divisor of the predecessor

The prime lengths just obtained might repeat. How many different prime rows can have short lengths?

Fix $K$ and a height $h$. The [threshold theorem](OPOrbitFar.lean) chooses $N$ first. For every odd perfect $n>N$ and every prime $p\mid n$ with $n\le Kp^3$, the preceding factorization can be chosen so that a [single full power](OPOrbitLong.lean) $q^j$ of $C$ satisfies

$$
q\ge 4K+h+1,\qquad q\mid Z=\frac{p+1}{2},\qquad
\sigma(q^j)=r^x,\qquad j+1>h+1,\qquad j+1\mid r-1.
$$

Here $j+1$ is an odd prime. Thus even the largest prime divisor of $r-1$ must exceed any prescribed height once the threshold is chosen. This concerns a possible odd perfect count in the stated range. It gives no example of such a count.

### Counting the two exponents

Set $m=h+1$, $J=4K+m$, $W=(4m+1)2m$. Ask the [earlier theorem](OPFocusReturn.lean) for more than $J+mW$ prime rows of $C$. As $R=uZ$ and $u<J$, any of those primes $q\ge J$ divides $Z$. The [nonempty family](OPOrbitBase.lean) already rules out $r=3$.

At such a row we have two returns modulo $q$. The sum $\sigma(q^j)=r^x$ gives $r^x\equiv1$. From $q\mid Z$ and $\sigma(r^k)=p$ we obtain $r^{k+1}+r\equiv2$. [Squaring](OPOrbitStepSquare.lean) gives

$$
r^L\equiv s\pmod q,\qquad L=2(k+1),\qquad s=(r-2)^2,\qquad 1<s\le r^2,\qquad r\nmid s.
$$

If $j+1\le m$, these returns [force $x<W$](OPOrbitMark.lean). To see why, suppose $x\ge W$. Set $D=2m$ and take $N'=\lfloor x/D\rfloor+1$. [Division with remainder](OPOrbitSize.lean) gives $DN'>x$ and $(2D+N')m\le x$. Then [the divisor scan](OPOrbitCompare.lean) forces $r^{2D+N'}\le q$. Otherwise $\sigma(q^j)\le (r^{2D+N'})^j<r^x$.

Now consider $s^i r^a$ for $0\le i<D$, $0\le a<N'$. Every entry is [less than $q$](OPOrbitLess.lean). Its residue depends only on the remainder of $Li+a$ upon division by $x$. A [repeated remainder](OPOrbitRect.lean) would give equal entries. Their multiplicities at $r$ give equal $a$, then $s>1$ gives [equal $i$](OPOrbitUnique.lean). Thus [there are at most $x$ positions](OPOrbitLimit.lean), contradicting $DN'>x$. This uses a positive return at $x$ without requiring it to be the first.

Assign each $q<J$ its own label. For $q\ge J$ with $j+1\le m$, assign [the label](OPOrbitLabel.lean) $J+jW+x$. Equal labels [recover both exponents](OPOrbitTag.lean). At a fixed positive exponent $j$, the sum $1+q+\cdots+q^j$ determines $q$. Hence the labels distinguish all short rows and lie below $J+mW$. The [finite count](OPOrbitInject.lean) supplies a remaining row with both $q\ge J$ and $j+1>m$.

### The odd part of the same predecessor

Write $r-1=2^t H$ with $H$ odd. The [same reading](OPResidueExact.lean) gives a square $Y\mid R$ with

$$
Y<u,\qquad \sigma(Y)\mid u,\qquad r\mid u^H-Y^H,\qquad r<u^H.
$$

[Split $R=YB$](OPResidueSplit.lean) by taking for $B$ the full prime powers whose sums are divisible by $r$. The remaining sum divides $u$. [The strict comparison](OPResidueSmall.lean) also handles $Y=1$. Since $\sigma(R)=r^k u$ is odd, every exponent in the odd $R$ is even.

For each $q^a$ in $B$, $q^{a+1}\equiv1\bmod r$ and $a+1$ is odd. The [two returns](OPResidueTail.lean) at $a+1$ and $2^t H$ imply $(q^a)^H\equiv1\bmod r$. Multiplying gives $B^H\equiv1$. Also $Z\equiv1\bmod r$, so $YB=R=uZ$ gives $Y^H\equiv u^H\bmod r$. The [gap is positive](OPResidueGap.lean) since $Y<u$. The [choice of $Y$](OPResidueParts.lean) precedes the choice of a power of two dividing $r-1$. [Removing all twos](OPResidueBound.lean) gives the stated bound.

## A strict decrease of prime lengths

Fix $K$ and a positive count $h$. The [new threshold](OPOrbitTail.lean) applies to every odd perfect $n$ beyond it and every prime $p\mid n$ satisfying $n\le Kp^3$. Use the same $r^k$, $C$ and $Z=(p+1)/2$ as above. In this section $L=k+1$, the prime length of the first sum $\sigma(r^k)=p$.

One full prime power $Y=q^j$ of $C$ satisfies

$$
Y\mid Z,\qquad \sigma(Y)=r^x,\qquad
4h<j+1<L,\qquad j+1\text{ is prime},\qquad j+1\mid r-1,\qquad hx\le k.
$$

Indeed the chosen $q$ exceeds $u$. Since $Y\mid C\mid uZ$, its **whole power** divides $Z$. Moreover $hx\le k$ holds simultaneously for **every** positive prime power $Y\mid Z$ with $\sigma(Y)=r^x$. This is a necessary restriction under the cubic comparison. To repeat the decrease we would have to derive the same hypotheses for the next divisor sum. In particular $r^x$ can have exponent greater than one, and the next half reading has not been supplied.

### Reading a full power in both sums

For $x=1$, the identity $(q-1)r+1=qY$ gives $q\mid r-1$. Together with $Y\mid p+1$ this [lifts the return](OPOrbitUnitStep.lean) to $qY$ since

$$
r^{k+1}+r-2=(r-1)(p+1).
$$

Multiplying by $q-1$ and using $(q-1)r\equiv-1$ gives $(2q-1)(q-1)^k\equiv\pm1\pmod{qY}$. The [size comparison](OPOrbitUnit.lean) forces $j\le k$. Merely knowing $q\mid Z$ would lose the modulus. For $r=13$, $q=3$, $j=2$, $k=10$ the half reading is divisible by three but not nine, and the return fails modulo $27$.

For $x\ge2$ divide $L=ux+c$ with $c<x$, using $u$ locally for the quotient. Write $H=(q-1)^u$. Since $(q-1)r^x+1=qY$ and $Y\mid p+1$, the [two signs](OPOrbitSign.lean) give

$$
r^c\equiv\pm(r-2)H\pmod Y.
$$

The sides [cannot be equal](OPOrbitUnequal.lean) because $1<r-2<r$ and $r$ is prime. Consequently $Y\le r^c+(r-2)H$. Multiplying by $r$ and using $r^{c+1}\le r^x<2Y$ gives [$Y\le rH$](OPOrbitRatioHeight.lean). Squaring yields

$$
Y^2\le r^2H^2\le r^x q^{2u}<qY q^{2u}.
$$

Hence [$j\le2u$](OPOrbitRatio.lean). Since $2u\le ux\le L$ and $L$ is odd, $j\le k$ here too. Equality at the selected length would give $L=j+1\mid r-1$, so $p=\sigma(r^k)\equiv L\equiv0\pmod L$. This contradicts $L<r\le p$ and primality, giving the [strict decrease](OPOrbitDrop.lean).

### A bound uniform over the half reading

Take $m=4h$, $W=(4m+1)2m$ and $B=m+hW$. When $k>B$, any such sum with $j+1\le m$ has $x<W$ by the [earlier short length bound](OPOrbitMark.lean). For $j+1>m$ we have $4h\le j$. If $x=1$, use $j\le k$. Otherwise $2h\le u$ gives $2hx\le ux\le k+1\le2k$. Thus [one threshold](OPOrbitUniform.lean) works for all those powers. Requesting height $B$ in the preceding existence result gives the selected prime length above $B+1$ on the very same candidate.

## Every remaining prime power

Fix $K,h$ before choosing $n$ or $p$. Suppose a sufficiently large odd perfect $n$ has a prime divisor $p$ with $n\le Kp^3$. In the [factorization](OPMixedFar.lean#L34)

$$
n=pAR,\qquad A=r^k,\qquad p=\sigma(A),\qquad 2Z=p+1,\qquad R=uZ,\qquad \sigma(R)=Au
$$

we can take $2h<k$ and $h\le r$. Here $p$ occurs once, $r\nmid R$, $k+1$ is prime and $u$ is odd with $1<u<4K$.

For **every** prime $q\mid R$ take its full power $Y=q^j$ in $R$. The [same comparison](OPMixedRows.lean) gives

$$
\sigma(Y)=g r^x,\qquad r\nmid g,\qquad g\mid u,\qquad 2hx\le k,\qquad \sigma(Y)^h<A.
$$

This includes $q\mid u$. The bound on the sum holds for every shorter power of $q$ dividing $R$ by comparison of scans. For example, $\sigma(3)<\sigma(9)$ even though $4\nmid13$. Only the full power supplied the factorization of the sum.

[Returning to $n$](OPMixedSeparation.lean#L21), $r\ne p$, $A<p$ and every prime divisor $q\ne p$ has $q^h<A$. For $q$ outside $\{p,r\}$ **every power** $Y$ of $q$ dividing $n$ satisfies $Y^h<A$. Indeed, cancel $p$ and $A$ from the divisibility test to put $Y$ in $R$. For $q=r$ the prime bound follows directly from $h<k$.

### Why the multiplier does not hide a large power

Put $m=2h$ and $T=3+(m+3)m$. Apply the [large predecessor divisor theorem](OPOrbitFar.lean) at height $m+mT+16K$. This ensures $4u\le r$ and $k>mT$. The [full power scan](OPMixedFactor.lean) gives $g\mid u$ by stripping all copies of $r$ from $\sigma(Y)$ and using $\sigma(Y)\mid\sigma(R)$.

Suppose $mx>k$. Divide $k+1=vx+c$ with $0\le c<x$, so $v\le m$. Set
$$
G=r-2,\qquad C=r^c,\qquad H=[g(q-1)]^v.
$$
For any positive common divisor $D$ of $Y$ and $Z$ the [two geometric identities](OPMixedSign.lean) give
$$
r^{k+1}\equiv-G,\qquad g(q-1)r^x\equiv-1\pmod D.
$$
Multiplication gives $C\equiv\pm GH\pmod D$. Since $1<G<r$, $G$ cannot divide $C$, so equality is excluded even for the positive sign.

Take $D=\gcd(Y,Z)$. From $Y\mid uZ$ the [scaled greatest divisor property](OPMixedPart.lean) gives $Y\le uD$. Using $D\le C+GH$, $rC\le r^x\le\sigma(Y)<2Y$ and $4u\le r$ gives $2uC\le Y$, hence [the bound](OPMixedSmall.lean) $Y\le 2urH$. Keeping this common divisor matters. For $q=3$, $Y=9$, $r=13$, $k=10$ and $u=3$, the local equations give $Z\equiv3\bmod9$. The whole $Y$ divides $uZ$ even though it does not divide $Z$.

Either $q\mid u$ or $Y\mid Z$. In the latter case use $D=Y$. The [signed expansion](OPMixedPrime.lean) of $(q-1)^v$ modulo $Y$ discards multiples of $q^j$. Each remaining power is at most $Y/q$, and the two retained sums are bounded by $2^vY/q$. With $2C\le Y$ and $G\nmid C$, [this forces](OPMixedCut.lean) $q\le 2G(2g)^v$. In either case $q\le r^{m+2}$ and $g(q-1)\le r^{m+3}$. Consequently
$$
r^x\le\sigma(Y)<2Y\le4urH\le r^T.
$$
Now $x<T$ contradicts $k<mx$. Thus $2hx\le k$. With $2h<k$ we have $h(x+1)<k$, so [raising the sum](OPMixedPower.lean) gives $\sigma(Y)^h\le r^{h(x+1)}<A$.

## An odd multiplier just above the double reading

For fixed $K$ and any fixed positive $H$, [one threshold](OPCubicFar.lean) suffices for all odd perfect $n$ above it and primes $p\mid n$ satisfying $n\le Kp^3$. There are an odd $u$ and a positive gap $D$ with

$$
8<u<2K,\qquad 2n+D=up^3,\qquad HD<p^3.
$$

Use the preceding factorization at height $4KH$, giving $Hu\le r$. Write $p=A+B$. The [geometric identity](OPCubicGap.lean) yields $rB+1=p$. Thus $Y=Bp-A>0$ and
$$
A(p+1)+Y=p^2,\qquad HuY\le rY<p^2.
$$
[Multiplying by $up$](OPCubicProduct.lean) gives the asserted gap $D=upY$. By the [strict cube bound](OPQuadCube.lean), $8p^3<2n$. Also $up^3=2n+D<(2K+1)p^3$. Since $u$ is odd, [the upper endpoint](OPCubicLower.lean) is strictly below $2K$.

For example, take $K=5$. These inequalities alone leave only $u=9$. The [uniform bound](OPCubicUniform.lean) applies to every prime divisor $p$ of every sufficiently large candidate, with no cubic upper assumption. For each fixed $H\ge1$ it gives $9Hp^3<2Hn+p^3$, or $(9H-1)p^3<2Hn$ in ordinary coordinates. When $n>5p^3$ this last inequality holds directly. Taking $H=4$ gives $35p^3<8n$. The threshold may grow with $H$. Fixing $n$ and then sending $H$ to infinity would discard that dependence. This necessary condition neither supplies a prime in the specified range nor excludes all odd perfect counts.

## Excluding eleven in the same factorization

The inequality $8<u<2K$ discarded information. The very same $u$ must satisfy

$$
p=\sigma(A),\qquad A=r^k,\qquad 2Z=p+1,\qquad R=uZ,\qquad \sigma(R)=uA.
$$

We can [keep these equations](OPRaiseSelect.lean) and the gap estimate together. Increase the height from $4KH$ to $4KH+T'$ for a prescribed floor $T'$. This gives both $Hu\le r$ and $T'\le r$. If $u=9$, then $3\mid R$ and $r\nmid R$, so $r\ne3$. The [ninefold exclusion](OPRaiseNine.lean) now applies to this very $R$. Thus $11\le u<2K$.

### A prime multiplier with two possible lengths

The [next exclusion](OPRaiseCycle.lean) needs no perfect count. Fix odd primes $E,F$ with $F=2E+1$ and $3^{E-1}>F$. Put $B=2F^3$ and $T=B^F$. If $r>T$ and $p=\sigma(r^k)$ are prime, $2Z=p+1$ and $FZ$ is odd, then

$$
\sigma(FZ)\ne F r^k.
$$

Suppose the readings agree. [Split off](OPRaiseSplit.lean) a full power $q^J$ in $FZ$ whose sum supplies $F$. Its base differs from $F$, the exponent $J$ is even, and the remaining factor is a square whose sum divides $r^k$.

1. The [return of the powers](OPRaiseTurn.lean) compares $q^{J+1}$ and $q^{2E}$ modulo $F$. If $q$ returns the unit, $F$ divides $J+1$. Otherwise $E$ divides $J+1$ and $F$ divides the sum of length $E$.
2. In the second case that shorter sum is at least $3^{E-1}>F$ and divides $Fr^k$, so it also contains $r$. The [length comparison](OPRaiseLength.lean) rules out any further repetitions. In the unit case the prime length comparison gives $J+1=F$. In both cases $J+1$ is one of $E,F$ and $r\mid\sigma(q^J)$.
3. If $q<B$, the [whole sum](OPRaiseHigh.lean) is at most $B^F<r$. Hence $q\ge B$. At either length the [second reading](OPRaiseCase.lean) from the [sevenfold argument](#excluding-the-sevenfold-return) gives
   $$
   \sigma(q^J)=Fr,\qquad J+1\equiv U\pmod r,\qquad U=2JF(q-1).
   $$
4. The [size comparison](OPRaiseMiss.lean) gives $FU\le B(q-1)\le q^2\le q^J<Fr$. Both $U$ and $J+1$ are below $r$. Equality of their residues forces equality of an even and an odd count.

### A stronger bound for every prime divisor

[Take $E=5,F=11$](OPRaiseEleven.lean). Choose the base floor above $T$ and retain any earlier requested floor. The [same factorization](OPRaiseFar.lean) now has

$$
13\le u<2K,\qquad 2n+D=up^3,\qquad 0<HD<p^3.
$$

For $K=6$ this is impossible. More generally, for each fixed $H\ge1$ there is a [single threshold](OPRaiseUniform.lean) above which **every** prime divisor of an odd perfect count satisfies

$$
13Hp^3<2Hn+p^3,\qquad\text{equivalently}\qquad (13H-1)p^3<2Hn.
$$

Use $K=13$ for the factorization. When $n>13p^3$ the inequality follows directly. Taking $H=1$ gives $6p^3<n$ and taking $H=4$ gives $51p^3<8n$, each above its own threshold. These are necessary conditions.

At $F=13$ the half predecessor is composite. In fact $\sigma(3^2)=13$ supplies the entire multiplier without supplying $r$, and $\sigma(3^8)=13\cdot757$ permits a longer multiple of that short length locally. Neither example satisfies the full set of equations by itself. The argument leaves the multiplier $13$ and larger possibilities to be examined.

## A uniform threshold for prime powers

Choose any count $K$. There is [one threshold](OPCapBeyond.lean) $N$ such that every odd perfect count $n>N$ satisfies

$$KQ^2<n\quad\text{for every prime power } Q>1 \text{ dividing }n.$$

The order of the choices matters. $N$ is fixed before the endpoint, prime and exponent. There is no assumption that any such endpoint exists.

### How the threshold follows from a bound on the multiplier

Suppose $n\le KQ^2$. [Extend](OPCapTransfer.lean) $Q$ to the full power $A=p^k$ of the same prime in $n=Am$. Read the divisor sum at the two factors. Since $2m=v\sigma(A)$ and $A\le\sigma(A)$, we have

$$vA^2\le2n\le2KQ^2\le2KA^2.$$

Thus $v\le2K$. For each positive $v$, we will [bound $A$](OPCapFixed.lean) by a count chosen using only $v$. [Induction through $2K$](OPCapBand.lean) gives one bound $D$ for the entire range. Take $N=2KD^2$. This contradicts $n>N$.

### What limits a full power at fixed multiplier

Use the [preceding descent](OPShareLimit.lean) with $t=v$. Write $L=k+1$. We have $p^i\le 2(vL)^2$, $k\le i+vx$, and a full power $Y=q^j$ of $m$ with $\sigma(Y)=g p^x$, $1<g\mid v$. In particular $Y\mid v\sigma(A)$ and $p\nmid v$.

If $k\le2i$, put $J=i+1$ and $B=24+2v^2$. Were $J>B$, we would have $J\ge25$ and $L\le2J$, giving the impossible chain

$$2^i\le p^i\le2(vL)^2\le4J^3<2^i.$$

The [last comparison](OPCapShortIndex.lean) uses the recovered doubling inequality. Hence $J\le B$ and [squaring](OPCapShort.lean) gives $A\le(2(2vB)^2)^2$.

If $2i<k$, the exponent $x$ is positive and $x\le k$ because $p^x\mid\sigma(m)=v p^k$ and $p\nmid v$. [Divide the length](OPCapLength.lean) by $x$ to obtain

$$L=ux+c,\qquad c+r=x,\qquad r>0,\qquad 1\le u\le2v.$$

Put $G=g(q-1)$, $H=G^u$, $H'=HG$, $C=p^c$ and $D'=p^r$. The geometric sums give $G p^x+1=qY$ and $Y\mid v(p^L-1)$. Reading $L$ first as $ux+c$ and then using $L+r=(u+1)x$ gives [two linked returns](OPCapReturnPair.lean) modulo $Y$

$$vC\equiv(-1)^u vH,\qquad vH'D'\equiv(-1)^{u+1}v.$$

The signs abbreviate the two possible addition and divisibility statements. Since $g>1$ divides $v$ and $p\nmid v$, we have $C\ne H$. Also $H'D'>1$. In either sign case $Y\le v(C+H)$ and $Y\le v(H'D'+1)$. Now $CD'=p^x\le Y$ by the [prime power sum bound](OPCapBase.lean) and $g\ge2$. [Cancelling](OPCapAdjacent.lean) gives

$$D'\le v(H+1),\qquad C\le v(H'+1).$$

We still need to control $q$. If $q>v$, then $Y\mid\sigma(A)$ and the first return holds with multiplier one. [Induction](OPCapFold.lean) writes $(q-1)^u$ modulo $Y$ as $a-b$ with $a,b\le2^u(Y/q)$. The step takes the difference between the shifted and unshifted readings. A shift reaching $Y$ contributes zero. If $q>2(2g)^u$, both $g^u a$ and $g^u b$ are below $Y/2$. Also $2C\le CD'\le Y$. The two sides of the signed congruence therefore lie below $Y$ after moving the negative term across. Equality of rows would imply $g^u\mid C$, which is [impossible](OPCapPrime.lean).

Together [these comparisons](OPCapMixed.lean) give $q\le v$ or $q\le2(2g)^u$. With $T=2v$, $E=T+1$ and $B'=v(v+2(2v)^T)$ we have $G\le B'$, $H,H'\le (B')^E$ and $k\le Ex$. This gives the [second bound](OPCapEnvelope.lean)

$$A\le (CD')^E\le\big(v((B')^E+1)\big)^{2E}.$$

The sum of the two bounds works in either case. The argument still allows $v$ to grow with the endpoint. Setting $K$ after observing $n$ does not ensure that $n$ exceeds the corresponding threshold.

## Four times every prime cube

Every prime divisor $p$ of a positive odd perfect count $n$ [satisfies](OPQuadCube.lean)
$$
\boxed{4p^3<n.}
$$
For a single occurrence, write $n=pm$, $2X=p+1$, $m=Xv$ and $\sigma(m)=pv$. Keep the full power $A=r^k$ in $m$ with $\sigma(A)=pj$ and $j\mid v$. The [strict comparison $8p<v$](OPQuadStrict.lean) uses two cases.

### When $j>1$

We have [$12A\le jv$](OPQuadNonunit.lean), so $8pj<12A\le jv$ by the geometric reading.

- If $r\nmid p+1$, then $A\mid v$. Both $j$ and $v/A$ are odd and [at least three](OPQuadFree.lean). The only pair with $jv<12A$ is $j=3$, $v=3A$. Here [$3\nmid p+1$](OPQuadTriple.lean). Indeed, if three divided $p+1$, then $p\ne3$ and the [length test](OPDonorThree.lean) on $\sigma(A)=3p$ would give $k=2$, hence $p\equiv1\pmod3$. Since $m$ and $\sigma(m)$ are odd, [$m$ is a square](OPSquareRead.lean). Thus $3\mid v$ and $3\nmid p+1$ force [$9\mid v$](OPQuadSquare.lean). This would put three in both $A$ and $\sigma(A)$.
- If $r\mid p+1$, write $L=r-1$ and $v=ji$. Since $j+1$ is an even multiple of $r$, [either $j\ge4L$ or $j+1=2r$](OPQuadBack.lean). In the first case the [gap](OPQuadGap.lean) gives $Lv>Lv-i\ge3A$. In the second, $j\ge9$ and [factoring the gap](OPQuadFactor.lean) gives $A\le ri$. Thus [$3A\le3ri\le2ji=2v$](OPQuadHalf.lean), so $12A\le8v\le jv$.

### When $j=1$

Here $A\mid v$ and $v\ge9A$. For $r\ge5$, the [ninefold exclusion](OPTriCycle.lean) gives $v\ge10A$, while $4p<5A$. For $r=3$ we already have $v\ge11A$. Equality would give $\sigma(11X)=11A$, so $11X$ would be a square. Yet $X\equiv1\pmod3$ by the [first reading](OPCycleOnce.lean), making [$11X\equiv2\pmod3$](OPQuadEleven.lean). Thus [$v\ge12A$](OPQuadUnit.lean) and $8p<12A$.

In either case [$8p^2<(p+1)v=2m$](OPQuadSingle.lean), so $4p^3<n$. For a repeated prime, [apply the dividing power bound](OPTripleLimit.lean) to $p^2$ to get $4p^3\le3p^4<n$. This necessary condition leaves odd perfection open.
