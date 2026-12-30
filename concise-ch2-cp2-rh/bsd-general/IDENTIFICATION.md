# Which equality is still missing?

[The deposited manuscript](https://zenodo.org/records/20807682) identifies the arithmetic and analytic evaluations by their local nodes and invokes a common rank. The [finite-span argument](../../papers/bsd-compact-dual/tex/main.tex#L324) starts with a single span. [The application to elliptic curves](../../papers/bsd-compact-dual/tex/main.tex#L614) needs a reason the two global readings measure that same span with the same multiplicity.

Lean now proves a precise local agreement, including the quantifier order. For **one fixed rational pair**, equality on the curve is equivalent to all the specified prime tests on that pair. Every cell of a prime grid uses that same test. The order reading keeps **how many** cells passed at each prime. It then takes a growth test on a sequence of sums. The local agreement by itself says nothing about how often those sums can be taken while still passing the growth test.

Here is the identification of the two sides of [BUBSD](BUClaim.lean) with the [rank conjecture in Wiles's formulation, pages 1–2](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf). This is an ordinary mathematical argument **outside Lean**. Read counts, signed counts, fractions and row agreement in their usual arithmetic sense, with the closed-family tests ranging over all the indicated families. This interpretation does not assert a semantic completeness theorem for the underlying logic.

## Which curves are covered?

Every elliptic curve over the rationals has a short integral equation
$$
E\colon y^2=x^3+Ax+B,\qquad D=4A^3+27B^2\ne0.
$$
For example, denominators in a short rational model can be cleared by scaling $x,y$ by a common denominator raised to powers two and three. The discriminant of the short equation is $-16D$. [BUMask](BUMask.lean) reads $h=6D^2$. Thus $h\ne0$ is exactly nonsingularity, and the primes dividing $h$ include all primes of bad reduction. Extra omissions are harmless for order. Neither minimality of the equation nor rational torsion is required.

## Why count strict enlargements?

In ordinary coordinates an affine abscissa remembers a point together with its inverse. To a [closed family](BULine.lean) add the point at infinity $O$ and both signs at every accepted abscissa. This gives precisely a subgroup of $E(\mathbb Q)$.

To see this, compare with the [chord and tangent law](https://math.mit.edu/classes/18.783/2013/LectureNotes2.pdf#page=1). A vertical line adds inverse points and is already accounted for by $O$. Substituting a nonvertical line $Y=mX+b$ in the equation gives
$$
X^3-m^2X^2+(A-2mb)X+B-b^2=0.
$$
For two distinct abscissas on this line the third is forced by $x+y+z=m^2$. For a repeated input $x=y$ with $z\ne x$, the two distinct roots $x,z$ and the sum force the missing root to be $x$. This is exactly tangency. A triple with all abscissas equal adds no new position, even if that line has no triple contact. Conversely, every actual nonvertical chord or tangent satisfies the sum rule. Therefore closure gives all sums, and a subgroup satisfies all closure tests. In particular the empty affine family represents the trivial subgroup. The intersection in [BUSpan](BUSpan.lean) corresponds to adjoining a point and taking the generated subgroup.

Let $H$ be the old subgroup and $P$ a point with the proposed new abscissa. The quotient
$$
(H+\mathbb Z P)/H
$$
is cyclic. The [interval test](BUInterval.lean) says that it is nonzero and **every nonzero subgroup has a proper nonzero subgroup**.

* A finite nonzero cyclic group contains a subgroup of prime order. This subgroup has no intermediate subgroup, so the test fails.
* In an infinite cyclic group every nonzero subgroup is infinite cyclic. Doubling its generator produces a strictly smaller nonzero subgroup, so the test passes.

Thus an accepted choice has infinite order modulo the preceding choices. This equivalence uses only the cyclic quotient, without a lattice of heights or a choice of basis in the Lean definition. In particular a point of infinite order can still fail if some nonzero multiple is already in $H$.

By Mordell's theorem, $E(\mathbb Q)$ is a finite torsion group plus a free abelian group of rank $r$. A choice increases the dimension of the rational span of the images in the free group exactly when it has infinite order modulo $H$. A rational dependence can be cleared to an integral dependence, then multiplied by the order of the torsion remainder. The converse follows by taking the image of any multiple in $H$. The images of a basis of the free part have rational point lifts. This proves both directions of
$$
\boxed{\mathrm{BUIndependent}(j)\ \Longleftrightarrow\ j\le r.}
$$

## Why count divisor passes?

At $p\nmid h$, the zero test on the square of $x^3+Ax+B-y^2$ gives the usual affine points modulo $p$. Add one for infinity to get $N_p$. The [column update](BULocal.lean) begins with $u_0=v_0=1$ and reads
$$
v_{k+1}=v_k-N_p u_k,\qquad u_{k+1}=p u_k+v_{k+1}.
$$
Consequently $u_1=1+p-N_p=a_p$ and $u_{k+2}=a_pu_{k+1}-p u_k$. These are the coefficients of $(1-a_pT+pT^2)^{-1}$. The omitted primes contribute zero at positive powers. [BUProduct](BUProduct.lean) multiplies one reading for each full prime power in the index. In the region of absolute convergence its Dirichlet series is exactly
$$
D_E(s)=L(E,s)\prod_{p\mid h}P_{E,p}(p^{-s}).
$$
At the center each omitted denominator is nonzero. At good reduction it gives $\#E(\mathbb F_p)/p$ on a smooth model. At bad reduction it gives $1$ or $1\pm 1/p$. See [MIT 18.783, local factors and modularity](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=10). Hence the central orders agree.

Write $b_0(n)$ for those product coefficients and set
$$
b_{j+1}(n)=\sum_{d\mid n}b_j(d),\qquad
M_j(N)=\sum_{n\le N}(N+1-n)b_j(n).
$$
The [previous analytic calculation](../bsd-order/IDENTIFICATION.md#why-the-divisor-scan-detects-multiplicity) applies unchanged. Its inputs are a weight-two elliptic curve series, a finite omission and $j$ fixed. Each divisor pass multiplies the series by $\zeta(s)$. The double running sum detects the pole at one of $D_E(s)\zeta(s)^j$. With $r'$ the order of $D_E$ at one, $M_j(N)/N^2$ tends to zero for $j\le r'$. For $j>r'$ its main term is a nonzero polynomial in $\log(N+1)$ of degree $j-r'-1$, up to an error tending to zero. In particular the first failure has limit $D_E^{(r')}(1)/(2r'!)$. The Lean box comparison against every fixed positive integer multiple is precisely the little-oh condition. Thus
$$
\boxed{\mathrm{BOFades}(\mathrm{BUCoeff},j)\ \Longleftrightarrow\
j\le\operatorname{ord}_{s=1}L(E,s).}
$$

## What does a proof now require?

The two boxes identify the sides separately. Equality of the two initial segments for every short integral equation with $h\ne0$ is precisely rank BSD over $\mathbb Q$. For $A=0$, $B=d^3$, the omitted primes are exactly those dividing $6d$. The [earlier two-isogeny reading](../bsd-order/IDENTIFICATION.md#the-arithmetic-question) and the new closure reading therefore ask the same rank question in ordinary coordinates. No formal equivalence of the two arithmetic constructions is claimed here.

[bu_universal](BUGeneral.lean) reduces the question internally. Establish smallness at depth zero. Then prove that **one more** divisor pass stays small exactly when some chain at the current depth admits a new interval with the intermediate-family property. Neither direction of that latter implication follows from the identification of individual cells given here. A proof that both conditions test the same surviving directions, with multiplicity, would supply the missing comparison. No argument about the refined leading coefficient is used.

[The comparison with marked cells](../bsd-removal/README.md) now tests this distinction directly. The same locations at almost every prime identify the marked points. Matching the counts after deletion determines the depth of a divisor reading, even for dependent marks. [bv_universal](../bsd-removal/BVRemoval.lean) reduces the question to whether the size test on each such reading detects the existence of an independent selection producing it.
