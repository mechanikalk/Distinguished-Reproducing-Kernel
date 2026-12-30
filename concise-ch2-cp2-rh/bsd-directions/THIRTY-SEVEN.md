# A direction on each cubic

Does rank two require two distances of the kind detected by [BNPoints](BNRead.lean)? **No.** An ordinary calculation at $d=37$ gives rank two and central order two with no such pair of distances. This is an external test of the proposed identification. Lean covers the general measurement laws at this scale. The argument on this page and the [finite numerical checks](check_217.py) are separate.

## Keep the same abscissa

In the [two measured equations](IDENTIFICATION.md) try the same abscissa $X=V$ on the two cubics, with $B=3Y$. Then
$$
9(X^3+d^3)-X(X^2+6dX-3d^2)=(4X+3d)(2X^2-3dX+3d^2).
$$
The second factor is strictly positive, since eight times it is $(4X-3d)^2+15d^2$. Thus the shared abscissa has to be $-3d/4$. The point condition becomes
$$
64Y^2=(4^3-3^3)d^3=37d^3.
$$
For $d>0$ this has a rational solution exactly when $d=37a^2$ with $a$ nonzero rational, as seen by squaring $8Y/(37d)$. Choosing the same abscissa and tripling the ordinate was a question. This calculation fixes the abscissa and the square class of $d$ once that question is asked.

Take $d=37$, $X=V=-3d/4$, $Y=d^2/8$, $B=3Y$. Then the first distance $R=X+d=d/4$ has class $37$, and the companion has class $-111$.

## The two distances that the first cubic cannot supply

Use the same [descent formula and valuation argument](ORDER.md#count-the-distance-classes) as at 217. Since $37$ is prime, the first image is contained in $\{1,3,37,111\}$. The anchor and the displayed point supply the generators 3 and 37, so this is the whole image. The only two classes outside the anchor classes are 37 and 111. Their product has class 3 and each one's square has class 1. No pair passes the three exclusions.

The companion image contains $\{1,-3,37,-111\}$. The only other candidates are their negatives. Any such candidate in the image would put $-1$ in the image by multiplication. For $-1$ the equation would require a primitive pair $M,Z$ with
$$
N^2=-M^4+6dM^2Z^2+3d^2Z^4.
$$
Modulo three the only possibility is that three divides both $M$ and $N$. Reducing modulo nine now forces three to divide $Z$ as well. Thus the companion image has exactly four elements.

The ordinary rank formula gives $2^{r+2}=4\cdot4$, hence $r=2$. Equivalently $A_{37}=B_{37}=2$ in the [paired count](IDENTIFICATION.md). At 217 the same rank arose with $A_{217}=4$ and $B_{217}=1$.

## The central order is also two

The argument for [the central order at 217](ORDER.md#which-external-fact-forces-vanishing) applies with the following changes. The positive fundamental discriminant 37 is coprime to 72. The [conductor formula](https://www.math.mcgill.ca/radziwill/QuadraticTwists.pdf#page=2) gives $N=36\cdot37^2=222^2$. Each of $2,3,37$ has conductor exponent two, hence [additive reduction](https://www.lmfdb.org/knowledge/show/ec.conductor). The three omitted factors are trivial. The order-three automorphism is the same. Positive rank gives central vanishing by [Coates–Wiles, Corollary 6.5](https://web.ma.utexas.edu/users/sl55444/Writings/Essay.pdf#page=28).

Here $c=\pi/111$, so $4/5<\exp(-c)<37/38$ by $3<\pi<4$. Use [the same power series and bounds](ORDER.md#a-finite-certificate-for-one-sign-change) with cutoff 1000, upper endpoint $37/38$, lower endpoint $1/2$ and sign sample $4/5$. The call to [split_example](check_217.py) checks all the following facts in integer and rational arithmetic.

* There are 119 nonzero coefficients through 1000. The tails of the series and derivative are each bounded in absolute value by $1/50$.
* Including the tail, $g(v)>4/5$ on $[0,1/2]$ and $g(4/5)<-1/10$.
* Seven intervals cover $[1/2,37/38]$. The largest upper bound on $g'$ including the tail is $-45342346847/62500000000$.

Thus $H(1)<0$ and there is just one sign change on $[1,\infty)$. Reflection forces sign $+1$. Subtracting the vanishing zeroth moment gives [the positive second derivative](ORDER.md#read-the-order), and therefore central order two. This example excludes using two independent distances on the first cubic alone to recognize a double global zero.

