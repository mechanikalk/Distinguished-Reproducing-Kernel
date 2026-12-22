# Four residues for a coprime sum

**Ordinary abc is still open.** The question from *Explain the special RH case* was whether the same return can decide many inputs and persist as the endpoint moves. The [interval argument for the unit column](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/README.md#testing-a-whole-range-with-one-count) asks about $x^2+1$. Its test for a large prime and the two consecutive gcds suggested trying the same operation on all three terms of a sum. The proof here uses the recovered powers, prime multiplicities, gcd and the [common return of units](AbcFoldPeriod.lean) already available to this package. There is no proof import from the other thread.

## The exact test

For every cutoff $H$ the [construction](AbcWindowClock.lean) supplies a single positive exponent $t\ge H$, before choosing a sum or a base. For any positive $a+b=c\le H$, test a positive base $s$ by

$$
 s^t\equiv0\pmod a,\qquad s^t\equiv0\pmod b,\qquad
 s^t\equiv0\pmod c,\qquad a^t\equiv1\pmod b.
$$

[All four readings hold](AbcWindowHit.lean) exactly when $a,b$ are coprime and $\operatorname{rad}(abc)\mid s$. Thus on a coprime sum the least successful positive base is the radical itself. The divisibility statement is stronger. It fixes the entire set of successful bases. A noncoprime pair has none. All equality and uniqueness claims use row agreement.

The [unit test](AbcWindowZero.lean) works because a common divisor would divide both $a^t$ and its predecessor. Conversely, a unit returns by the choice of $t$. For each positive modulus $n\le H$, every attained multiplicity $j$ satisfies $j<p^j\le n\le t$. Hence $n\mid s^t$ exactly when each prime of $n$ occurs in $s$. This proves the three zero tests even for arbitrarily high multiplicities. Modulus one is allowed.

There is also a [transfer without a prescribed period](AbcWindowEarly.lean). If these four readings occur at **any** positive exponent, the common-divisor argument already forces coprimality, and every prime in the three terms must divide $s$. The same readings then occur at every simultaneous return exponent covering the sum. Individual arbitrary exponents need not all work.

## How one power splits every modulus

Take the first positive common period of the unit readings through $H$ and multiply it by $H+1$. This supplies one possible $t$. Any positive common period at least $H$ gives the same tests. The chosen multiple is a witness. No minimality is asserted for it.

For any positive base $s$ use the same consecutive counts $X=s^t$ and $Y=X-1$ for every positive $n\le H$. [Lean derives](AbcWindowProject.lean)

$$
 X^2\equiv X\pmod n,\qquad
 A=\gcd(X,n),\quad B=\gcd(Y,n),\quad AB=n,\quad \gcd(A,B)=1 .
$$

* For every $p^j\mid n$, if $p\mid s$ then $p^j\mid X$. Otherwise $s$ is a unit modulo $p^j$ and $p^j\mid Y$. [The multiplicity order](AbcWindowProduct.lean) therefore gives $n\mid XY$.
* As $X=Y+1$, this gives the idempotence equation. For the product of gcds, [scaling the first gcd by $Y$](AbcWindowSplit.lean) gives $n\mid AY$. Scaling the second by $A$ gives $n\mid AB$. The two gcds share only the unit, so $AB\mid n$.
* [Every divisor $i$ of $n$](AbcWindowReading.lean) divides $A$ precisely when all its primes divide $s$. It divides $B$ precisely when it is coprime to $s$. These two descriptions characterize the factors up to rows independently of the cutoff or the chosen return exponent. If $s=1$, $Y$ is zero and the whole modulus occurs in $B$.

For example $n=72$ and $s=6$ give $(A,B)=(72,1)$. With $s=2$ they give $(8,9)$. This distinction matters for abc. A test that kept only the presence of two without supplying its whole power would lose the factor eight in the second reading.

## What the transfer leaves open

For $k>0$ find a common $h$ such that whenever $c>h$ and $s^{k+1}<c^k$, no positive exponent gives the four readings. [The exclusion](AbcWindowEarly.lean) mentions no prime, radical, gcd, coprimality or period predicate. The only structural conditions on $a,b,c,s$ are positivity and the sum. The proof shows that **this exclusion is equivalent to ordinary abc**.

In one direction use the [ordinary tail bound](AbcTail.lean) and $r\mid s$, where $r$ is the radical. In the other direction a large exceptional sum would pass at $s=r$, taking $H=c$. [The two transfers](AbcWindowTest.lean) keep the threshold before all the inputs. The earlier tail proof turns that threshold into one coefficient for the whole range, including the smaller heights.

For example, $1+8=9$ has first base $6$. The isolated exponent $3$ already works since $6^3=216=8\cdot27=9\cdot24$ and $1^3=1$. Conversely a hit forces both two and three to divide its base. At $k=5$ we have $6^6=46{,}656<59{,}049=9^5$. This is one small exceptional height. The threshold is allowed to cover it.

Why does the prime-transfer result alone leave a step? Stability identifies **which bases** succeed. It gives no lower bound of the required size for the first one. In fact, for each proposed $M$ the [linear counterexamples](AbcWindowTest.lean) exhibit a hit with $Ms<c$ that persists at every covered endpoint. This excludes an argument based on a fixed linear ratio. It leaves the smaller exponent demanded by abc undecided. The [other restricted question](DIRECT.md) measures the same difficulty for differences of squares.

[The next comparison](BAND.md) uses the two gcds in the opposite direction. It fixes a base using the primes through a cutoff, then tests which primes of the height the base misses. A mixed reading gives a lower bound for every successful base.

[The public theorem](AbcReturn.lean) proves the [new laws](AbcWindowLaws.lean) before recording. The [closed instance](AbcModel.lean), [dependency ledger](FOUNDATIONS.md) and [audit instructions](README.md#verification) apply to this result as well.
