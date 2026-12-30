# A short classical check for the selected curve

For $E\colon Y^2=X^3+8$, the global central zero is simple. Here is a check in ordinary mathematics that uses the same point counts and **does not take the analytic rank as an input**. It is separate from the Lean proof. It checks this one identification of values. It gives no general transfer of vanishing orders from the finite trace.

## External inputs

* The [class of conductor 576](https://www.lmfdb.org/EllipticCurve/Q/576/e/) lists the coefficients $[0,0,0,0,8]$ for 576.e4. Use the conductor $576$, functional equation sign $-1$ and trivial factors at two and three from [its L-function data](https://www.lmfdb.org/L/EllipticCurve/Q/576/e/). The sign here is the sign of the completed L-function.
* Use [modularity over the rationals](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=13) and [Cremona, §2.13, Proposition 2.13.1](https://wstein.org/edu/Fall2003/252/references/cremona-algs/Cremona-Algorithms_for_modular_elliptic_curves.pdf#page=44). In Cremona's notation the Fricke eigenvalue is the negative of the functional equation sign. Thus here it is $+1$ and the proposition applies with $r=1$.

## A bound from the original point with blank ordinate

Write $A_p$ for the number of affine hits modulo $p$. The [count bound](BQBound.lean) and [repeated column bound](BQPower.lean) are the internal part of the argument. At each $p>3$ the abscissa $-2$ has just one ordinate, zero. Every other abscissa has at most two. Thus
$$
1\le A_p\le 2p-1,\qquad |a_p|=|p-A_p|\le p-1.
$$

Write $a_m$ for the Dirichlet coefficients, with $a_1=1$. The [good local polynomial](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf#page=2) gives $a_{p^{k+1}}=a_p a_{p^k}-p a_{p^{k-1}}$ for $k\ge 1$. Inductively,
$$
|a_{p^{k+1}}|\le (p-1)p^k+p\,p^{k-1}=p^{k+1}.
$$
The passage to all positive integers here uses the classical Euler product. By multiplicativity $|a_m|\le m$. The two trivial factors give $a_m=0$ unless $m$ is coprime to six. This estimate requires no square-root bound.

## The first term dominates

The negative sign forces $L(E,1)=0$. Set $c=2\pi/\sqrt{576}=\pi/12$ and $I(x)=\int_1^\infty e^{-xt}\,dt/t$. The derivative formula cited above gives
$$
\tfrac12 L'(E,1)=I(c)+\sum_{m>1}\frac{a_m}{m} I(mc).
$$
With $u=e^{-c}$ the integrand gives $I(mc)\le u^{m-1}I(c)$. The possible indices beyond one are $5+6j$ and $7+6j$ for $j\ge 0$. The absolute tail is at most
$$
I(c)\,\frac{u^4+u^6}{1-u^6}.
$$
Since $e^c>1+c>5/4$, we have $u<4/5$, so
$$
u^4+2u^6 < (4/5)^4+2(4/5)^6=14592/15625<1.
$$
Consequently $L'(E,1)>0$ and the order is exactly one.

## What this settles

Under the [ordinary group interpretation of the generation proof](../bsd-height/README.md#what-this-identifies-in-ordinary-coordinates), the free rank is also one. Locally at the center the analytic function can therefore be written
$$
L(E,1+h)=T(-3+h)\,U(h),\qquad T(z)=3+z,\qquad U(0)=L'(E,1)\ne0,
$$
where $U$ is holomorphic. This is an order-preserving identification for this curve, obtained **after** checking the derivative. Merely naming the same center would leave open whether $U(0)$ vanishes. The conductor, global sign, modularity and derivative formula have not been derived in Lean. Neither the rank equality for all curves nor the refined leading coefficient formula follows from this example.
