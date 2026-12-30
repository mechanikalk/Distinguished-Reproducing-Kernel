# Excluding the three divisor readings

**Alternative proof in ordinary labels.** The [formal exclusion by repeated lengths](DIVISOR-CHAINS.md#why-every-prime-cube-is-smaller-than-the-sum) avoids the product estimate below. The [cycle equivalence](OPCycleExact.lean#L37), [two distinct contributions](OPCycleTwo.lean#L28), [simultaneous congruence](OPCycleWeight.lean#L43), [restriction on individual lengths](OPExactFour.lean#L19) and [lower bound on $r$](OPLongExact.lean#L50) have Lean proofs. This argument estimates the total size of the correction. The integer code checks only the indicated finite inequalities.

Let $N$ be odd and positive and let $p$ be prime. The cycle theorem identifies the conjunction
$$
\sigma(N)=2N,\qquad p\mid N,\qquad 2N\le p^3
$$
with the existence of a prime $r$, a nonnegative exponent $k$ and positive counts $A,C$ satisfying
$$
N=pAC,\qquad A=r^k,\qquad \sigma(A)=p,\qquad 2C=p+1,\qquad \sigma(C)=A.
$$
We will derive a contradiction from these readings. This would give $p^3<2N$ for every prime divisor of an odd perfect number. It leaves the existence of odd perfect numbers open.

## What each full power of C contributes

Both $p$ and $C$ are odd. Since $\sigma(1)=1$, we have $k\ge1$, so $r$ is odd as well. The equality $2C=p+1$ gives $C>1$ and
$$
2C=2+r+\cdots+r^k\equiv 2+r\pmod{r^2}.
\tag{1}
$$

Split $C$ into its full prime powers $q_i^{e_i}$, with distinct odd primes $q_i$ and $e_i\ge1$. Put $H_i=e_i+1$. By [multiplicativity on coprime factors](OPCoprimeProduct.lean#L19), the readings multiply to $r^k$. Each exceeds one, so for each $i$ there is an integer $a_i\ge1$ with
$$
1+q_i+\cdots+q_i^{H_i-1}=r^{a_i},\qquad
q_i^{H_i}=1+(q_i-1)r^{a_i}.
\tag{2}
$$
The second equality is the [geometric identity](OPGeometric.lean#L18). The first equality makes $H_i$ odd and at least three. It also rules out $q_i=r$ by reduction modulo $r$.

By [op_donor_length_free](OPDonorLength.lean#L37) we have $r\nmid H_i$ for **every** factor. Write $q=q_i$ and suppose $r\mid H_i$. Grouping consecutive blocks of length $r$ shows that
$$
S=1+q+\cdots+q^{r-1}
$$
divides $r^{a_i}$, as in [op_length_dvd](OPLength.lean#L40). Since $S>1$, we have $r\mid S$, and hence $q^r\equiv1\pmod r$. The [prime return](OPPeriodFiveReturn.lean#L74) gives $q^{r-1}\equiv1\pmod r$. Indeed multiplication by $q$ permutes the nonzero residues, so the product of those residues cancels. Thus $q\equiv1\pmod r$.

Write $q=1+rz$. Then $q^j\equiv1+jrz\pmod{r^2}$ by induction, whence
$$
S\equiv r+rz\,\frac{r(r-1)}2\equiv r\pmod{r^2}.
$$
Here $r$ is odd. Exactly one copy of $r$ divides $S$, although $S>r$ and $S\mid r^{a_i}$. This contradiction is the [unit class obstruction](OPDonorSmall.lean#L19).

## The first correction to the unit

Let $L=\prod_i H_i$ over all the full powers in $C$. We have just proved $r\nmid L$. Let $I$ consist of the indices with $a_i=1$, put $m=|I|$ and put $D=\prod_{i\in I}H_i$, with empty product one.

For an integer $w$ divisible by $r$, the rule $(1+w)^j\equiv1+jw\pmod{r^2}$ follows by multiplying once more by $1+w$. Since two is invertible modulo $r^2$, (1) gives
$$
2C^L\equiv2+Lr\pmod{r^2}.
$$
On the other hand, by (2),
$$
C^L=\prod_i\left(1+(q_i-1)r^{a_i}\right)^{(L/H_i)(H_i-1)}.
$$
Every term with $a_i\ge2$ contributes one modulo $r^2$. Products of two corrections divisible by $r$ also vanish modulo $r^2$. Comparing the two readings, cancelling $r$ and then cancelling $L/D$ modulo $r$ gives
$$
r\mid B,\qquad
B=2\sum_{i\in I}\frac{D}{H_i}(H_i-1)(q_i-1)-D.
\tag{3}
$$
The cancellation of $L/D$ is valid even if some lengths repeat outside $I$, since no length is divisible by $r$. The [formal scan](DIVISOR-CHAINS.md#combining-every-contribution) accumulates the sum in (3) as $U$. It can use any extra scale prime to $r$ giving the required power comparison, so it needs no ordered list of all the factors.

If $m=0$, then $B=-1$, which is impossible. When $m>0$ each summand including its factor two exceeds $D$, since $H_i,q_i\ge3$, so $B>0$. When $m=1$, writing the single pair as $(H,q)$, we get
$$
0<B=2(H-1)(q-1)-H<q^{H-1}<r.
$$
For the middle bound, start at $H=3$ with $q^2-4(q-1)=(q-2)^2>0$. Increasing $H$ by one multiplies the power by $q\ge3$ and the expression $2(H-1)(q-1)$ by at most two. Thus (3) forces $m\ge2$. The [Lean proof](DIVISOR-CHAINS.md#two-distinct-powers-with-the-same-prime-sum) reaches this conclusion by removing just one full power and testing for a return of the remaining product.

## The possible lengths for the exact reading r

For $i\in I$ the reading in (2) equals the prime $r$. Consequently $H_i$ is prime. Any factorization of the length into two integers greater than one would split the sum into a product of two integers greater than one. These lengths are distinct since the sum is strictly increasing in $q_i$ at a fixed length. As the bases increase, the lengths must strictly decrease.

No length can be three. Otherwise one representation gives $r=q^2+q+1$ and a second gives $r=1+z+\cdots+z^{2a}$ with $a\ge2$. Since
$$
r>z^{2a}+z^a+1,
$$
we have $q>z^a$. Both $q$ and $z$ are odd, so $q>z^a+1$. But
$$
q(q+1)=r-1=z(1+z+\cdots+z^{a-1})(z^a+1).
$$
Each of the three factors on the right is smaller than the prime $q$. For the middle one use $(z^a-1)/(z-1)<z^a$. This is impossible.

Thus the $m\ge2$ lengths in $I$ are distinct primes at least five. In particular $q_i^4<r$ for each $i\in I$. Equation (3) now gives
$$
0<B<2mD\,r^{1/4}.
$$
It remains to prove the elementary bound
$$
(2mD)^4<r^3.
\tag{4}
$$

## Bounding the product of the lengths

Choose $b$ with $2^{b-1}\le r<2^b$. At least one length is at least seven, so $r\ge1+3+\cdots+3^6=1093$ and $b\ge11$. From $2^{H_i-1}\le q_i^{H_i-1}<2^b$ we get $H_i\le b$, hence $m\le b$.

First, the product $P(j)$ of all primes at most $j$ satisfies $P(j)\le4^j$ for every positive integer $j$. The cases $j=1,2$ are direct. An even $j>2$ contributes no new prime. For $j=2a+1$ with $a\ge1$, each prime strictly above $a+1$ and at most $2a+1$ occurs in the numerator of
$$
\binom{2a+1}{a}=\frac{(a+2)\cdots(2a+1)}{1\cdots a}
$$
and misses the denominator. Their product divides this integer. It counts the subsets of size $a$ among $2a+1$ objects. Their complements have size $a+1$, so the two equally large collections together contain at most $2^{2a+1}$ subsets. This gives
$$
P(2a+1)\le P(a+1)2^{2a}\le4^{a+1}2^{2a}=4^{2a+1}
$$
by induction.

For $b\ge200$ at most five bases in $I$ are below $17$, namely $3,5,7,11,13$. For every other base,
$$
2^{4(H_i-1)}<q_i^{H_i-1}<2^b.
$$
By distinctness of the prime lengths,
$$
D\le b^5 P(1+\lfloor b/4\rfloor)\le4b^5\,2^{b/2}.
$$
Therefore
$$
(2mD)^4\le(8b^6)^4\,2^{2b}<2^{3(b-1)}\le r^3.
$$
The strict inequality uses $(8b^6)^4<2^{b-3}$. It holds at $b=200$. From one step to the next the left side grows by at most $(201/200)^{24}<2$, while the right side doubles.

For the remaining finite ranges $b_0\le b\le b_1$, sort the $m$ bases increasingly. The $i$th base is at least the $i$th odd prime $Q_i$. Its length must satisfy
$$
Q_i^{H_i-1}<2^{b_1}.
$$
Set the initial cap to $b_1+1$. Choose the largest prime length at least five strictly below the current cap that passes this inequality, then take that length as the new cap. Stop when none is possible. This bounds every actual length from above in its own position. Indeed the first choice is maximal, and if the previous choice bounds the previous actual length, the next actual length is still among the permitted choices. Hence the constructed list is at least as long as the actual list, and its product bounds $D$.

| Range for $b$ | Upper bound for $2mD$ |
| --- | --- |
| 11–15 | 140 |
| 16 | 2310 |
| 17–21 | 2730 |
| 22–27 | 52360 |
| 28–33 | 950950 |
| 34–40 | 23483460 |
| 41–54 | 949238290 |
| 55–76 | 975138934770 |
| 77–116 | 112852178828308920 |
| 117–200 | 138210479882076245209736170 |

In every row the fourth power of the displayed bound is strictly below $2^{3(b_0-1)}$. This proves (4) throughout the finite range. The following Python code uses only integer operations to reproduce the table and check the two large-range constants.

```python
def prime(n):
    return n >= 2 and all(n % d for d in range(2, n))

assert (8 * 200**6)**4 < 2**197
assert 201**24 < 2 * 200**24

lo = 11
for hi in (15, 16, 21, 27, 33, 40, 54, 76, 116, 200):
    odd = [n for n in range(3, hi + 1, 2) if prime(n)]
    count, product = 0, 1
    for length in reversed(odd[1:]):
        if odd[count]**(length - 1) < 2**hi:
            product *= length
            count += 1
    bound = 2 * count * product
    assert bound**4 < 2**(3 * (lo - 1))
    print(lo, hi, bound)
    lo = hi + 1
```

## Conclusion and proof boundary

By (4), the correction in (3) satisfies $0<B<r$, contradicting $r\mid B$. Thus the three readings cannot close in ordinary positive integers. Applied to the cycle equivalence, this excludes the case $2N\le p^3$.

The formal scan gives $r\le B$ and [$D\mid r-1$](OPWeightLengths.lean#L34). To exclude the cycle in Lean by this route, one still needs to bound $U$ in terms of the number of exact contributions, prove (4) and certify the finite comparisons. The computation above supplies no premise to the Lean development. The [strict bound on all prime divisors](OPPrimeStrict.lean#L44) follows independently of (4).
