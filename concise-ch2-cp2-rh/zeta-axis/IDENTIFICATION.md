# Which function does the compact diagonal give?

The compact table gives a direct representation of the Riemann zeta function. The separate question about its zeros can be phrased entirely in terms of finite diagonal sums with an explicit error bound.

## The internal calculation

Write $x_n$ for the comparison row reached by starting at zero and adding the unit $n$ times. We use $x_n$ in a formula without choosing one preferred name for that row. The [index proof](RHZetaIndex.lean) shows that two names correspond to the same index exactly when they give the same comparisons. The [positive Gaussian elements](RHZetaArithmetic.lean) give precisely the rows $x_1,x_2,\ldots$, for every recovered quarter turn. All occurrences of positivity here refer to the cone of squares of self-adjoint scalars.

At the $n$th row the pairing, the compact diagonal and the length therefore have the following readings in ordinary integer coordinates.

| Index | $N(x_n)$ | $K(x_n,x_n)$ | $\sqrt{\sqrt[3]{K(x_n,x_n)}-1}$ |
|---:|---:|---:|---:|
| 1 | 1 | 8 | 1 |
| 2 | 4 | 125 | 2 |
| 3 | 9 | 1,000 | 3 |
| 4 | 16 | 4,913 | 4 |
| $n$ | $n^2$ | $(1+n^2)^3$ | $n$ |

[Lean](RHZetaDiagonal.lean) proves the first two equalities for all indices and **every name** of a table output. It proves the equality of the finite evaluations for every operation and every function of the output index. For example, one may add values, or retain the ordered sequence. The internal recursion `AxisSection` starts at zero, advances by one unit, and observes the compact diagonal at the new point. Starting at zero contributes no term. Its definition contains no natural number index. Natural numbers enter the separate comparison with that recursion.

## The external identification

Use the positive real roots in the last column. They are unambiguous at every positive index. Use $r^{-s}=\exp(-s\log r)$ with the real logarithm of the positive length. This is the conventional Mellin evaluation, an external specialization of the finite comparison. The formal return law alone has not been shown to select this evaluation uniquely.

For $s=\sigma+i t$ and $M\ge1$ put

$$
A_M(s)=\sum_{n=1}^{M}
 \left(\sqrt[3]{K(x_n,x_n)}-1\right)^{-s/2}
 =\sum_{n=1}^M n^{-s}.
$$

For $\sigma>1$ this converges absolutely to $\zeta(s)$ by the [defining series, DLMF §25.2(i)](https://dlmf.nist.gov/25.2#i). Every positive integer occurs once. Counting paths, all Gaussian elements or all ideals would give different coefficients. There is no need to cancel a Dirichlet $L$-factor. The scalar $s$ in this formula is external. Its action as a complex exponent has not been constructed inside Lean.

## A criterion for zeros using only finite sections

We can continue this same expression into the strip without substituting an Euler product there. Here is a direct error estimate, using the trapezoidal form of Euler–Maclaurin summation. Compare [DLMF §25.2(iii)](https://dlmf.nist.gov/25.2#iii). Set

$$
B_M(s)= A_M(s)-\frac{M^{1-s}}{1-s}-\frac12 M^{-s},
\qquad s\ne1.
$$

For $f(x)=x^{-s}$ the difference of consecutive sections is

$$
\begin{aligned}
B_{M+1}-B_M
&=\frac{f(M)+f(M+1)}{2}-\int_M^{M+1} f(x)\,dx\\
&=\frac12\int_M^{M+1}(x-M)(M+1-x)f''(x)\,dx .
\end{aligned}
$$

The second line follows by integrating twice by parts. The quadratic weight, including the factor $1/2$, is between $0$ and $1/8$. Since $f''(x)=s(s+1)x^{-s-2}$, the differences sum absolutely and locally uniformly for $\sigma>-1$ away from $s=1$. Their limit agrees with the defining series for $\sigma>1$, so uniqueness of analytic continuation identifies the limit everywhere in this domain. Summing the bound from $M$ to infinity gives

$$
\left|\zeta(s)-B_M(s)\right|
\le \frac{|s(s+1)|}{8(\sigma+1)}M^{-\sigma-1}.
$$

Consequently, in the open critical strip,

$$
\boxed{\displaystyle
\zeta(s)=0\quad\Longleftrightarrow\quad
\forall M\ge1,\quad 8(\sigma+1)\, M^{\sigma+1}|B_M(s)|\le |s(s+1)| .}
$$

Necessity follows from the error estimate. For sufficiency the same inequalities force $B_M(s)\to0$. No assumption about the real part being $1/2$ enters either direction. This is an infinite family of explicit finite tests. Passing a finite subset alone cannot certify a zero by this argument.

## An exact check on the trace interpretation

The first section already separates the two zero tests. At $M=1$ we have $B_1(s)=-(1+s)/(2(1-s))$. Thus every zeta zero in the strip must satisfy

$$
 |s(s-1)|\ge4(\sigma+1),\qquad
 |2s-1|^2\ge16(\sigma+1)-1>15.
$$

The second bound uses $4s(s-1)=(2s-1)^2-1$ and the triangle inequality. It excludes the entire region $|2s-1|^2\le(\sqrt5+1)^2=6+2\sqrt5<11$. On the line the necessary bound improves to $|2s-1|^2\ge23$.

The [two-step trace calculation](../trace-window/RHWindowSample.lean) gives a zero at $s=(1+i)/2$. Its shift is $-1$. The roots $1+i$ and $1-i$ have sum and product $2$, and their squares sum to zero. This parameter has $|2s-1|^2=1$. Hence even an exact shared-shift trace zero at a prime power need not be a zeta zero. The comparison uses the ordinary complex interpretation of these coordinates. It needs no numerical zero list, approximation to a trigonometric function or proposed off-line zero.

The function identification and this obstruction are compatible. The diagonal sum is a global function of the exponent. The [prime trace test](../trace-window/README.md) evaluates words at the algebraic shift $(2s-1)^2$. A proof that every zero satisfying the boxed condition forces $s+\bar s=1$ would settle RH. A one-way implication into an appropriate trace criterion could suffice. Equality of the two unrestricted zero sets at the same parameter is ruled out. The continuation, estimates and external interpretation in this note are mathematical arguments outside the Lean replay.
