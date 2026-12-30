# A simple trace zero with nonzero global central value

For $Y^2=X^3+1$ the two live points $(0,1)$ and $(2,3)$ select the same reference $-3$ as the earlier curve. [Lean proves the two-point comparison](BYExample.lean). The analytic argument below takes place in ordinary mathematics. It shows that the same order identification cannot apply to both curves.

## External inputs

The curve occurs as 36.a4 in [class 36.a](https://www.lmfdb.org/EllipticCurve/Q/36/a/). Use conductor 36 and trivial factors at two and three from the [local data](https://www.lmfdb.org/L/EllipticCurve/Q/36/a/). Neither the global sign nor the analytic rank is needed as an input. Interpret the recovered count rows as ordinary nonnegative integers and their remainders as the ordinary point scan.

By [modularity, Theorem 24.33](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=13), take the normalized weight-two newform $f$ of the curve. Its Fourier coefficients obey the [one-prime rule](../bsd-product/BXRule.lean), since the good local denominator is $1-(p-A_p)X+pX^2$ and the two omitted factors are trivial. The [coefficient comparison](BYCounts.lean) puts every product pair in the graph of these coefficients, supplies a pair for every positive index and bounds its magnitude. In particular
$$
a_1=1,\qquad a_2=a_3=a_4=0,\qquad |a_m|\le m.
$$

## Positivity before using reflection

For $t\ge1$ put $v=e^{-\pi t/3}$. Since $\pi/3>1$ we have $0<v<1/2$. The entire tail relative to the first term satisfies
$$
\left|\frac{f(it/6)}{v}-1\right|
\le\sum_{m\ge5}m v^{m-1}
<\sum_{m\ge5}\frac{m}{2^{m-1}}=\frac34.
$$
Thus $H(t)=t f(it/6)>0$ on the whole interval, including $t=1$.

By the [Fricke and Mellin identities, Cremona §2.8](https://wstein.org/edu/Fall2003/252/references/cremona-algs/Cremona-Algorithms_for_modular_elliptic_curves.pdf#page=30), $H(1/t)=wH(t)$ with $w=\pm1$. Since $H(1)>0$, necessarily $w=+1$. Splitting the integral at the fixed point gives
$$
\frac{3}{\pi}L(E_1,1)=2\int_1^\infty H(t)\frac{dt}{t}>0.
$$
The coefficient bound gives exponential decay at infinity. The global order is therefore zero. The [arithmetic comparison](RANK.md) separately derives rank zero, agreeing with the [class entry](https://www.lmfdb.org/EllipticCurve/Q/36/a/). Lean here proves the finite closure of the exhibited seed, a weaker statement.

## Consequence for identification

At $d=2$, the [corresponding estimate](../bsd-product/ORDER.md) gives a simple global zero. Both examples have the same simple trace zero, the same projective count at two and the same slope-one exchange after normalization. For $d=1$ even an arbitrary holomorphic factor $U$ cannot give $L(E_1,1+h)=(3+(-3+h))U(h)$ near zero, since the right side vanishes there. This rules out that particular uniform identification. Both examples agree with the [classical BSD rank equation](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf).
