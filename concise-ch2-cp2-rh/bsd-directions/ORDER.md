# Why the two ordinary orders agree at 217

Let $d=217$ and $E$ be $Y^2=X^3+d^3$. In ordinary mathematics,
$$
\operatorname{rank}E(\mathbb Q)=2=\operatorname{ord}_{s=1}L(E,s).
$$
The argument below uses the two distances selected in [BNWitness](BNWitness.lean) and the coefficient rule of [BYCounts](../bsd-twists/BYCounts.lean). No database rank, root number, decimal approximation to a central value or assumption of BSD is needed.

**This is an external identification.** Lean proves the line obstruction, the comparison with the two area measurements and the finite coefficient laws on the recovered rows. This note interprets those rows in the ordinary rational coordinates, uses named theorems about elliptic curves and modular forms, and checks finite inequalities with [integer and rational arithmetic](check_217.py). The analytic and group-theoretic arguments are outside the kernel.

## Count the distance classes

Use the [two-isogeny rank formula reviewed by Dixit, Murty and Pathak, §2](https://www.cmi.ac.in/~siddhi/Rank.pdf#page=2). In the coordinate $R=X+d$ the first cubic and its companion are
$$
Y^2=R(R^2-3dR+3d^2),\qquad B^2=V(V^2+6dV-3d^2).
$$
For an equation $Y^2=R(R^2+aR+b)$ take the class of $R$ modulo nonzero rational squares. The value at infinity is 1 and at $(0,0)$ it is the class of $b$. These maps are homomorphisms. Denote the two images by $I$ and $I'$. The formula gives
$$
2^{\operatorname{rank}E(\mathbb Q)+2}=|I|\,|I'|.
$$

A prime outside $b$ occurs with even exponent in $R$. For positive valuation the quadratic factor is a unit, and for negative valuation the cubic term has strictly smallest valuation. Thus representatives can be chosen among the signed squarefree divisors of $b$.

On the first cubic the quadratic factor is positive everywhere over the reals. The only possible classes are products of distinct factors from $3,7,31$. The anchor contributes 3. The points $(-42,3185)$ and $(1302,47089)$ contribute $175=7\cdot5^2$ and $1519=31\cdot7^2$. This gives all eight classes since the image is a subgroup. In particular the two point classes are independent after allowing the anchor.

On the second cubic the classes $1,-3$ occur at infinity and at the blank ordinate. For any candidate $b_1$ at a nonzero coordinate, write $V=b_1 M^2/Z^2$ with coprime integers $M,Z$ and $Z>0$. The equation gives
$$
N^2=b_1M^4+6dM^2Z^2-(3d^2/b_1)Z^4
$$
with $N=BZ^3/(b_1M)$ integral since its square is integral. For each remaining candidate the following test fails even modulo a single prime power.

| Modulus | Excluded $b_1$ |
| --- | --- |
| 16 | $-217,-93,-21,-1,3,7,31,651$ |
| 9 | $-31,-7,21,93$ |
| 49 | $-651,217$ |

The function `descent` in [the check](check_217.py) runs over all pairs modulo each listed prime power with at least one entry not divisible by the prime. It tests membership in the complete set of square residues. The table leaves $|I'|=2$. The formula gives rank two.

One can also see the independence of the displayed points directly in ordinary coordinates. If a nontrivial integral combination of them were torsion, take a nontrivial relation equal to zero by multiplying by the torsion order. The classes 7 and 31 force both coefficients to be even. Halving them gives a point killed by two. The only possibilities are infinity and the anchor, since $X^3+d^3$ has exactly one rational root. The anchor class 3 cannot be a product of classes 7 and 31. Thus the halved combination is again zero, contradicting the existence of a nontrivial relation with minimal sum of absolute coefficients.

## Which external fact forces vanishing?

The curve has complex multiplication. Over the complex numbers the map $(X,Y)\mapsto(\zeta_3 X,Y)$ for a primitive cube root of unity is an automorphism fixing infinity of order three. By [Coates–Wiles, as stated in Corollary 6.5](https://web.ma.utexas.edu/users/sl55444/Writings/Essay.pdf#page=28), a CM elliptic curve over $\mathbb Q$ with nonzero central value has only finitely many rational points. The points just found give infinitely many. Consequently $L(E,1)=0$. **The vanishing uses this external theorem.** Its use requires only infinitude, so it leaves the order to be determined.

## Recover the sign from the counts

The curve is the quadratic twist of [36.a4](https://www.lmfdb.org/EllipticCurve/Q/36/a/4) by the positive fundamental discriminant $217\equiv1\bmod4$, coprime to 72. The [twist conductor formula](https://www.math.mcgill.ca/radziwill/QuadraticTwists.pdf#page=2) gives $N=36d^2=1302^2$. The base curve has additive reduction at 2 and 3. The twist parameter is a local square at both primes since it is 1 modulo 8 and 1 modulo 3. The twist has additive reduction at 7 and 31 as well, by the [conductor exponents](https://www.lmfdb.org/knowledge/show/ec.conductor). Hence the four omitted local factors equal 1. All other primes have good reduction.

Use [modularity, Theorem 24.33](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=13) and the usual center $s=1$. Write $f$ for the normalized weight-two newform. Its coefficients $a_m$ have $a_1=1$, and for good primes
$$
a_p=p-\#\{(X,Y)\bmod p:Y^2=X^3+d^3\},\qquad
a_{pm}=a_pa_m-p\,a_{m/p}.
$$
Here $a_{m/p}=0$ if $p\nmid m$. All multiples of the four omitted primes have zero coefficients. The same rules and $|a_m|\le m$ follow on the ordinary interpretation of the [internal coefficient comparison](../bsd-twists/BYCounts.lean). For an independent bound, Hasse gives $|a_{p^k}|\le(k+1)p^{k/2}\le p^k$ at good primes $p\ge5$ by expanding the reciprocal local factor. Multiply over distinct primes.

Let $c=2\pi/\sqrt N=\pi/651$, $v(t)=\exp(-ct)$,
$$
g(v)=\sum_{m\ge1}a_m v^{m-1},\qquad H(t)=t f(it/\sqrt N)=t\,v(t)\,g(v(t)).
$$
The [Fricke relation and Mellin transform, Cremona §2.8](https://wstein.org/edu/Fall2003/252/references/cremona-algs/Cremona-Algorithms_for_modular_elliptic_curves.pdf#page=30) give
$$
H(1/t)=w H(t),\qquad
\Lambda(1+h)=\int_0^\infty H(t)t^h\frac{dt}{t},\qquad
\Lambda(s)=c^{-s}\Gamma(s)L(E,s).
$$
Here $w=\pm1$ is the root number, the negative of the Fricke eigenvalue.

## A finite certificate for one sign change

We have $91/100<v(1)<217/218$ by $3<\pi<4$, $e^{-c}>1-c$ and $e^c>1+c$. Put $u=217/218$ and $n=6001$. For both $g$ and $g'$ on $[0,u]$ the omitted terms beginning at $n$ have absolute sum bounded by
$$
\sum_{m\ge n}m^2u^{m-2}
\le\frac{n^2u^{n-2}}{1-u((n+1)/n)^2}<\frac1{50}.
$$
The ratio is maximal at the first term. All comparisons here are rational.

[The checker](check_217.py) computes $a_1,\ldots,a_{6000}$ directly from the residue counts and recurrence. Of these 527 are nonzero. It verifies three inequalities, including the tail.

* For $0\le v\le4/5$, the absolute contribution of the negative terms is less than $1/5$ by evaluation at $4/5$. Hence $g(v)>4/5$.
* At $91/100$, $g(v)<-1/10$.
* On $[4/5,u]$, $g'(v)<0$. For a subinterval $[a,b]$, evaluate the positive terms of the finite derivative at $b$ and its negative terms at $a$. Adding the tail gives an upper bound throughout the subinterval. Bisect an interval if the bound is inconclusive. The 20 accepted intervals cover the whole range and the largest upper bound is $-669265227749/10^{12}$.

Each polynomial evaluation rounds upwards after each Horner step in units of $10^{-12}$. Since every evaluation argument is nonnegative, induction preserves an upper bound even for negative partial sums. The checker uses integer ceiling division. The subdivision limit causes failure if a sign has not been established.

It follows that $H(1)<0$ and hence $w=+1$. There is exactly one $t_0>1$ at which $H$ changes sign, from negative to positive, as $v(t)$ decreases to zero.

## Read the order

Reflection gives an even function of $h$. Exponential decay at infinity and the reflection law justify differentiating the split integral. Its zeroth moment vanishes by Coates–Wiles. Subtracting that moment multiplied by $(\log t_0)^2$ gives
$$
\Lambda''(1)=2\int_1^\infty H(t)\big((\log t)^2-(\log t_0)^2\big)\frac{dt}{t}>0.
$$
Both factors inside the integral change sign at the same point. The order is exactly two since the completion factor is holomorphic and nonzero there.

Thus for this curve the double area zero and the global central zero have equal order. [The one-direction example](../bsd-product/ORDER.md) has a simple global zero on the same finite graph. This comparison does not establish that the distance test selects the global order on other curves, nor that all global analytic information has been recovered from the datum.

