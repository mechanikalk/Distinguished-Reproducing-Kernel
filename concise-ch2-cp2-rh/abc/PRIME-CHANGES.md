# Which changes in the least input matter?

Fix a positive comparison index $j$. Write $X_j(Y)$ for the [least positive input](FIRST.md) through cutoff $Y$. For every selected height $c\le Y$, the return $X_j(Y)^2+1$ has the unit residue at $c$. Here a height is selected at $j$ when some coprime sum of that height fails the unit comparison.

The least input divides each later least input. This makes the quotient
$$q_j(h)=X_j(h+1)/X_j(h)$$
a recovered positive count, unique up to row agreement. A quotient of one means the row stayed fixed. We ask which prime divisors of these quotients are necessary to detect failure of stabilization.

## Two tests for ordinary abc

Use powers of two $V=4\cdot2^t$ with $t\ge0$. For an arbitrarily large positive $K$, we may choose **one** such $V$ and **one** positive $j$ with $KV\le j+1$. We must then keep both fixed as the cutoff grows.

The [public laws](AbcRayLaws.lean#L19) identify **each** of the following statements with ordinary abc in the recovered counts.

* **Changes in one residue class.** For every $K$ we can choose $V,j$ as above and a cutoff $H$ so that [no quotient](AbcRayJump.lean#L17) $q_j(h)$ with $h\ge H$ has a prime factor $p\equiv1\pmod V$. This includes further occurrences of a prime already dividing $X_j(H)$.
* **A power bound on part of the input.** There is a fixed positive exponent $E$. For every $K$ we can choose $V,j$ as above and a cutoff $Z$ so that for [every $Y>Z$](AbcRayTest.lean#L28),
  $$ b\mid X_j(Y),\qquad \forall a\mid b,\ a\equiv1\pmod V
     \quad\Longrightarrow\quad b\le Y^E.$$
  The condition tests every divisor of $b$. Testing just $b$ would let prime factors in other classes cancel one another modulo $V$.

The exponent precedes $K$. The other choices can depend on $K$. Neither test imposes a growth bound on the factors from the other prime classes. Existence of the required cutoffs remains open.

## The part supplied unconditionally

The [first occurrence theorem](AbcRayBirth.lean#L26) identifies every prime of the least input. A prime $p$ divides $X_j(Y)$ exactly when it divides a selected height through $Y$. At the first occurrence some selected $c=h+1\le Y$ has $p\mid c$, $p\nmid X_j(h)$ and $p\mid q_j(h)$. Indeed the [change formula](AbcFirstJump.lean#L44) shows that the quotient divides $c/\gcd(c,X_j(h)^2)$ and that an unselected height gives the unit quotient. Conversely, $p\mid c\mid X_j(Y)^2$ gives $p\mid X_j(Y)$.

In particular, [through $Y\le V$](AbcRayNine.lean#L21) the only qualifying divisor $b$ in the second test is one. Every prime in that class exceeds $V$. The following result shows what a later selected height forces.

Take any positive $k$ and a selected height $c$ at $k$. For any recovered exponent $E\ge0$ put
$$P=2^{6E+1},\qquad K=P(k+1).$$
For **every** $V$ and $j$ in the indicated range the [forced divisor theorem](AbcRayForce.lean#L27) supplies $Y\ge c$ and $b>Y^E$ such that
$$
  \forall a\mid b,\quad a\equiv1\pmod V,\qquad
  b\mid x\quad\text{for every passing input }x\text{ through }Y\text{ at }j.
$$
In particular $b$ divides $X_j(Y)$. This applies to the same $b$ for all inputs. The proof places no limit on multiplicities.

[Starting with nine](AbcRayNine.lean#L49), which is selected at five, gives a violation beyond $V$ for every $V$ as soon as $j+1\ge6PV$. It also gives a prime in the indicated class and its first appearance. This family changes the index as the modulus grows. It leaves open the last change at a **fixed** index and modulus.

[Keeping the individual factors](PRIME-POWERS.md) allows one product to be followed through all later inner squarings. This gives an exact prime-power rule, a larger initial range for repeated factors and a comparison of the same product at every degree.

## Why these particular primes?

The choice to follow the outer squaring comes from asking what stays the same along the [earlier proof of forced growth](FIRST.md#what-one-selected-height-forces). That proof used coprimality of the successive heights. We now retain their actual prime divisors. The [negative unit calculation](FRESH.md#why-the-new-primes-are-large) originally applied to powers of three suggests examining the two readings of the same square at those primes.

### The two powers

[Place the summands symmetrically](SYMMETRIC.md). This gives a selected square of height $C=z^2\ge c$ at $4k+3$. Put the even leg $u$ first, so the first summand is $A=u^2$. For the Gaussian parameters $g<h$, we have $z=h^2+g^2$ and $u=2gh$. The [same decomposition](AbcRayStart.lean#L19) gives
$$
z+u=(h+g)^2,\qquad z-u=(h-g)^2 .
$$
The [outer squaring](AbcRayStep.lean#L18) has first summand $4AC$ and height $(A+C)^2$. The new roots $U=2uz$ and $Z=u^2+z^2$ satisfy $Z+U=(z+u)^2$ and $Z-U=(z-u)^2$.

Each step doubles the power and doubles the comparison index plus one. [After $t$ steps](AbcRayIndex.lean#L19) the two powers have exponent $q=2^{t+1}$, their sum is twice the current height root, and the new index plus one is $V(k+1)$ with $V=2q$.

For example, $1+8=9$ gives $z=65$ and $u=16$. The two powers are $9^2=81$ and $7^2=49$. At the next step $Z=4481$ and $U=2080$ give $9^4=6561$ and $7^4=2401$. The selected heights are $65^2$ at index 23 and $4481^2$ at index 47. All divisors of 65 are one modulo four. All divisors of 4481 are one modulo eight. These numbers illustrate the internal identities.

### From a prime of the height to its residue

Let $p$ divide the current height. It divides its root $z$ and misses the even first summand $u^2$ by coprimality. In particular it is odd and misses $z-u$. Write $a^q=z+u$ and $b^q=z-u$. Then
$$ a^q+b^q\equiv0\pmod p,\qquad p\nmid b^q .$$
[Multiplication by $(b^q)^{p-2}$](AbcRayPrime.lean#L19) turns the second term into one by the recovered prime return. Exchanging the two exponents makes the first term $(a b^{p-2})^q$. Thus this same base gives the negative unit at $q$ and the positive unit at $p-1$. The [order calculation](AbcNegativeOrder.lean#L86) gives $2q\mid p-1$.

Further outer steps double $2q$. The original $V$ still divides each subsequent modulus, so every such prime stays one modulo $V$.

### Why a large divisor survives

Take $6E+1$ more steps. The [earlier induction](AbcFirstGrowth.lean#L81) produces a divisor $B$ common to every gap covering the selected heights in its interval. The inner step supplies the powered current height. The outer step puts that current height into the next first summand, making it coprime to the next forced divisor. This permits multiplication of the two divisors. The [additional clause](AbcFirstGrowth.lean#L29) traces every prime of $B$ to one of the heights reached by outer squaring. Thus [every divisor of $B$](AbcRayDivisors.lean#L48) is one modulo $V$, including repeated prime powers.

For the current height $C$ use $u_0=C^P$ and $Y=u_0^3$. The [cube estimate](AbcFirstCube.lean#L32) gives $B\ge u_0^{6E+1}>Y^{2E}$. At the final index, and at every higher index by persistence of selection, $B$ divides the square of the least input $x=X_j(Y)$. Put $b=\gcd(B,x)$. The [gcd calculation](AbcRayInput.lean#L28) gives $B\mid b^2$ from $B\mid B^2$ and $B\mid x^2$. Hence $b>Y^E$. Every divisor of $b$ divides $B$ and $b$ divides every passing input.

## Why the identifications go both ways

Ordinary abc would [stabilize the least input](AbcFirstFixed.lean#L18) at every positive index. Then every later quotient equals one, giving the first test even at $V=4$.

Under the first test, every qualifying divisor of a later input is coprime to each intervening quotient. [Canceling those quotients](AbcRayJump.lean#L25) shows that the divisor already divides $X_j(H)$. The second test follows with $E=1$ and $Z=X_j(H)$. A divisor of an earlier input also divides $X_j(H)$.

Finally suppose the second test holds. For arbitrary positive $k$, set $K=2^{6E+1}(k+1)$ and take its witnesses $V,j,Z$. If $c>Z$ were selected at $k$, the forced divisor at $Y\ge c$ would violate the chosen bound. [All selected heights at $k$ are therefore at most $Z$](AbcRayTest.lean#L67). The [existing transfer](AbcTail.lean#L85) gives $C_k=Z^k$.

The choice of the outer branch serves this proof. The recovered rules force its two readings, their congruences and their effect on the same input. A proof of the missing large-cutoff estimate would complete the internal uniformity argument.
