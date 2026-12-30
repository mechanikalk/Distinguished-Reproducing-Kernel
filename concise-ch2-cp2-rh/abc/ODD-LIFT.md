# What changes when both summands are raised to the same odd power?

[The public result](AbcLiftLaws.lean) has three parts. It counts how each prime contributes to the change, bounds a family of powered sums uniformly in their degree, and tests the remaining pairs against the [count by prime support](SUPPORT-COUNT.md). **The all-pairs estimate remains open.**

The [power-difference construction](FOLD.md) addresses the representation issue by transforming every starting sum. It gives a separate comparison applicable to any positive degree.

## Which comparisons are forced?

Let $a,b$ be positive coprime counts with $a+b=c$. Use any odd degree $d=2i+1$, including one, and write

$$
x=a^d,\quad y=b^d,\quad z=x+y=cq,\qquad r=\operatorname{rad}(abc),\quad s=\operatorname{rad}(xyz).
$$

Powers preserve the primes of each input. The [earlier calculation](RAISED.md) recovers $q,u,g$ with

$$
s=ru,\qquad q=ug,\qquad
\frac{z}{\operatorname{rad}(z)}=g\frac{c}{\operatorname{rad}(c)}.
$$

That leaves two questions about the same $q$. How much does it owe to primes already dividing $c$? How much repetition can remain after accounting for the degree? Both can be asked through divisibility of the recovered rows. The choice to inspect odd powers exploits $c\mid z$. The datum singles out no particular degree.

[AbcRaisedLaws](AbcRaisedLaws.lean) supplies the data for each base and degree. [AbcLiftRecord](AbcLiftRecord.lean) applies to every such reading. The usual arithmetic notation below abbreviates relations and their witnesses. Equality of results means equality of rows. In particular, the fractions denote exact factors obtained from products.

## Old primes contribute exactly their multiplicities in the degree

Set $Z_j=a^j+b^j$ and $Q_i=Z_{2i+1}/c$. [Applying distributivity](AbcLiftStep.lean) twice and cancelling the positive $c$ gives

$$
Z_{2i+2}+abZ_{2i}=c^2Q_i,\qquad Q_{i+1}+abQ_i=Z_{2i+2}.
$$

Construct $T=a^2+bc$, so $T+ab=c^2$. The two equations advance [one simultaneous comparison](AbcLiftTrace.lean) from $Z_0=2$ and $Q_0=1$,

$$
Z_{2i}\equiv 2T^i,\qquad Q_i\equiv (2i+1)T^i\pmod{c^2}.
$$

Each prime $p\mid c$ misses $ab$ by coprimality and therefore misses $T^i$. At a prime degree the [second congruence](AbcLiftResidue.lean) decides whether $p\mid q$ and rules out $p^2\mid q$. It contributes one copy exactly when the prime degree equals $p$.

At a product of odd degrees, use the output of the first step as the input to the second. The intermediate sum is still divisible by $c$. The two quotients multiply to $q$, so the two multiplicities add. [Induction over prime factors](AbcLiftCount.lean) gives, with no restriction on their repetitions,

$$
p\mid c\quad\Longrightarrow\quad v_p(q)=v_p(d).
$$

Here $v_p$ is the recovered prime multiplicity. In particular, arbitrary repetitions at the old primes introduce no cost beyond the degree.

## What the new primes force

[The factor $u$](AbcLiftNew.lean) contains one copy of each prime dividing $q$ and missing $c$, and no other prime. This follows from cancelling the repeated part in the two readings of $z$. At prime degree $d$ each such $p$ satisfies $d\mid p-1$. Otherwise an [inverse exponent modulo $p-1$](AbcLiftOrder.lean) would turn equality of the two powered residues $a^d$ and $(-b)^d$ modulo $p$ into $p\mid a+b$. The proof represents the second base by $(p-1)b$ and uses the previously recovered prime return.

For $c>3$ and $d>1$, the larger summand is at least three. [Its power alone](AbcLiftSize.lean) covers $dc$. The other summand gives $q>d$. If no new prime occurred, the old-prime calculation would give $q\mid d$, a contradiction. At an odd prime degree $d$, a new prime is at least $2d+1$ by the predecessor comparison and parity. This gives [one growth step](AbcLiftGain.lean). The [composition proof](AbcLiftChain.lean) applies it at each factor in succession. The public proof [supplies the step](AbcLiftRecord.lean#L43) for that induction. Writing $\Omega(d)$ for the number of prime occurrences with repetition,

$$
c>3\quad\Longrightarrow\quad s\ge 2^{\Omega(d)}d\,r.
$$

This is an inequality. A prime that was new at one step is old at the next. The size condition matters. For example, $1^3+2^3=9$ introduces no prime beyond those in $1\cdot2\cdot3$.

## Isolate the remaining repetitions

[Define $E$](AbcLiftExcess.lean) by the divisibility comparison for every count $J$,

$$
g\mid dJ\quad\Longleftrightarrow\quad E\mid J.
$$

The recovered common divisor construction gives a positive $E$ and proves uniqueness up to rows. With $G=\gcd(g,d)$ it yields $g=GE$, $d=GF$ and $\gcd(E,F)=1$. The [independent prime count](AbcLiftTally.lean) gives

$$
v_p(E)=\max\{0,v_p(q)-v_p(d)-1\}.
$$

The proof splits at $v_p(q)\le v_p(d)+1$, using sums of counts in the other case. Every prime of $E$ is new. In particular, even a new prime can repeat in $q$.

The [checked example](AbcLiftExample.lean) starts with $3+8=11$. At degree three, $3^3+8^3=539=11\cdot 7^2$. The quotient is [the square of seven](AbcLiftFortyNine.lean) and $u=g=E=7$. The proof establishes [primality of seven](AbcLiftSeven.lean) by applying the new-prime comparison to $2^3+3^3$. It proves $7\le r$ for the first sum and supplies the estimate below at $k=2$ and $N=1$.

## A coefficient independent of the degree

Fix an exponent $k$ and a positive count $N$. Put $l=k+1$. The [same coefficient](AbcLiftUniform.lean) works for every base and every odd $d$ satisfying the indicated conditions,

$$
d\ge l,\quad g\le Nrd
\quad\Longrightarrow\quad
z^k\le (4Nl)^l s^l.
$$

It suffices that $E\le Nr$, since $g\mid dE$. Neither comparison requires divisibility by $r$. There is no bound on the multiplicities of the base primes.

For a strict larger summand, say $b$, we have $b\ge 2$ and $c\le 2b$. The [occurrence estimate](AbcLiftCost.lean) gives $d^l\le l^l2^{d-1}$. Since $d\ge l$, we have $2^{d-1}\le 2^l b^{d-l}$. Consequently

$$
(cd)^l\le (4l)^l b^d\le (4l)^l z.
$$

The identities $z=cug$ and $s=ru$ give $z\le (Ncd)s$ under the restriction. Raise to $l$ and [cancel the common positive $z$](AbcLiftHeight.lean). When $z^k\le s^l$, positivity of the coefficient suffices. In the other case the existing comparison of coprime summands excludes equality, so a strict larger summand exists.

## What every occurrence of the selected label must satisfy

Use a positive support parameter $Y$ and let $W=2^{21\omega(Y)}$, with $\omega(Y)$ counting distinct primes. Divide $Y=WJ+v$ with $0\le v<W$. The [label under test](AbcParcelFront.lean) is $j=J+1$. For an arbitrary positive coprime sum $x+y=z$ with $s=\operatorname{rad}(xyz)\mid Y$, suppose

$$
jY^k<z^k\le Y^{k+1}.
$$

The following test applies even when the summands have no common power representation. For **any** positive coefficient $H$, including one depending on this pair, [the next exponent forces](AbcLiftStop.lean)

$$
z^{k+1}\le H s^{k+2}\quad\Longrightarrow\quad Y<(WH)^{k+1}.
$$

Indeed $Y\le Wj$ gives $Y^{k+1}<Wz^k$. Multiply by $z$ and use the proposed upper bound and $s\le Y$ to obtain $z\le WH Y$. [Substitute into the first comparison](AbcLiftCross.lean), use $W\le WH$ and cancel $Y^k$. For every fixed $k,H$ the [bound on the cost per prime](AbcParcelPrice.lean) gives $(WH)^{k+1}<Y$ for all sufficiently large $Y$. Hence all occurrences past a common threshold violate that coefficient at the very next exponent.

Now fix any positive $N$ and apply this test with $H=(4N(k+2))^{k+2}$. For every sufficiently large $Y$ at which the label occurs, [each representation](AbcLiftFront.lean) $x=a^d,\ y=b^d$ with odd $d\ge k+2$ must have

$$
g>Nrd,\qquad E>Nr.
$$

The proof also produces an actual prime $p\mid E$ missing $c$, with $v_p(q)=v_p(d)+1+v_p(E)$. The threshold depends on $k,N$ and is common to the pairs and degrees. It need not work for all $N$ simultaneously.

## What is still missing?

[AbcLiftRemaining](AbcLiftReturn.lean) asks for each fixed positive $k$ to find some positive $N$ and a threshold beyond which no pair passing this last test has the selected label. The reverse implication uses the sum of the two cutoffs to exceed both. [Equivalence to ordinary abc](AbcLiftReturn.lean#L27) leaves existence of such a cutoff open. A pair with no qualifying representation passes the test vacuously. A pair with a representation can also survive if its excess is large enough. No argument here rules out either possibility for arbitrarily large $Y$.

The [earlier descent](AbcRaisedDescent.lean) would use a uniform bound at index $(k+1)d-1$ on all powered pairs of one fixed odd degree. For $k>0$ this exceeds $d-1$, the largest index allowed by the degree restriction above. Even a bound on $E$ alone in this range would leave that mismatch.

[abc_return](AbcReturn.lean#L33) obtains the marked solution from the unchanged selection, proves these laws, then records them. [abc_model](AbcModel.lean#L18) provides the closed realization. The [verification report](README.md#verification) distinguishes the inherited rules of the general theorem and the additional closed model dependencies.

