# A certified degree-two Jensen inequality

Date: 2026-09-17. Result: the actual Gaussian theta kernel satisfies the first nontrivial Jensen inequality, with a strict rational margin. The proof below uses elementary integral estimates and a finite exact integer/rational certificate. No floating-point values are used in the certificate.

The reproducible program is [check_degree_two_certificate.py](../scripts/check_degree_two_certificate.py), and its exact output is [degree-two-certificate.json](../results/degree-two-certificate.json). It uses only the Python standard library. Run it with:

```sh
python3 scripts/check_degree_two_certificate.py
```

## 1. Statement and reduction to simpler moments

Use the positive kernel already proved in Section 6 of the revised article:

\[
 W(u)=e^{u/2}(\Theta(e^u)-1),\qquad
 \Phi(u)=\tfrac12(W''(u)-W(u)/4)>0,
 \qquad M_k=\int_0^\infty\Phi(u)u^{2k}\,du.
\]

**Theorem.** The Gaussian theta moments satisfy

\[
 \boxed{\ 3M_1^2-M_0M_2>\frac3{10^6}>0.\ }
\]

Consequently the degree-two Jensen polynomial has two distinct negative real roots, and its two-by-two Hermite matrix is positive definite.

Define auxiliary moments

\[
 A_k=\int_0^\infty W(u)u^{2k}\,du
 =\int_1^\infty(\Theta(t)-1)t^{-1/2}(\log t)^{2k}\,dt.
\]

Twice integrating by parts, with \(W'(0)=-1/2\), gives

\[
 M_0=\frac14-\frac18A_0,\qquad
 M_1=A_0-\frac18A_1,\qquad
 M_2=6A_1-\frac18A_2.
\]

All these integrals are finite; all \(A_k\) and \(M_k\) are positive. It therefore suffices to prove

\[
 \boxed{\ A_0>\frac{31}{625},\qquad A_1<\frac3{625}.\ }
\]

These imply

\[
 M_0<\frac14,\qquad M_1>\frac{49}{1000},\qquad
 M_2<\frac{18}{625},
\]

and hence

\[
 3M_1^2-M_0M_2
 >3\left(\frac{49}{1000}\right)^2
  -\frac14\frac{18}{625}
 =\frac3{10^6}.
\]

Writing \(a_k=M_k/(2k)!\), the polynomial is

\[
 J_2(x)=a_0+2a_1x+2a_2x^2
 =M_0+M_1x+\frac{M_2}{12}x^2.
\]

Its discriminant is

\[
 M_1^2-\frac13M_0M_2>\frac1{10^6}.
\]

Its coefficients are positive, so its two distinct real roots must both be negative. The Hermite-matrix conclusion then follows from the proved finite-matrix equivalence.

## 2. Elementary theta bounds

For \(t\geq1\), put \(q=e^{-\pi t}\). We use the classical Archimedes bounds

\[
 a:=\frac{223}{71}<\pi<\frac{22}{7}=:b.
\]

In particular, \(q<1/20\): \(\pi>3\), while

\[
 e^3>\sum_{k=0}^8\frac{3^k}{k!}=\frac{89641}{4480}>20.
\]

Set \(R=\sum_{n\geq2}q^{n^2}\). Since
\(n^2\geq4+5(n-2)\) for every integer \(n\geq2\),

\[
 0<R\leq\frac{q^4}{1-q^5}\leq\frac{20}{19}q^4.
\]

The two-dimensional theta function factors as

\[
 \Theta(t)=(1+2q+2R)^2.
\]

The omitted positive terms give the lower bound below. For the upper bound, use

\[
 4R(1+2q)+4R^2
 \leq\left(\frac{88}{19}+\frac1{36100}\right)q^4<5q^4.
\]

Thus

\[
 \boxed{\ 4q+4q^2\leq\Theta(t)-1
 \leq4q+4q^2+5q^4.\ }
\]

We will also use the simpler global bound

\[
 \Theta(t)-1
 \leq\left(1+\frac{2q}{1-q}\right)^2-1
 =\frac{4q}{(1-q)^2}<5q.
\]

The first inequality uses \(n^2\geq n\) for positive integers.

## 3. Lower Riemann bound for A0 and upper bound for A1

Let \(\delta=1/1000\), \(N=4000\), and \(t_j=1+j\delta\), so \(t_N=5\).

The function

\[
 f(t)=\frac{4e^{-bt}+4e^{-2bt}}{\sqrt t}
\]

is decreasing and is a lower bound for the \(A_0\) integrand. Hence

\[
 A_0\geq L_0:=\delta\sum_{j=1}^{N}
 \frac{4e^{-bt_j}+4e^{-2bt_j}}{\sqrt{t_j}}.
\]

For \(t\geq1\),

\[
 \log t\leq\frac{t-1}{\sqrt t}.
\]

Indeed, substituting \(v=\tfrac12\log t\geq0\) reduces this to \(v\leq\sinh v\), obtained by integrating \(\cosh v\geq1\). Consequently

\[
 t^{-1/2}(\log t)^2\leq h(t):=\frac{(t-1)^2}{t^{3/2}}.
\]

The function \(h\) is increasing on \([1,\infty)\), since

\[
 h'(t)=\frac{(t-1)(t+3)}{2t^{5/2}}\geq0.
\]

Combining the theta bound with increasing \(h\) and decreasing exponentials, each interval contributes at most its right-endpoint \(h\) times its left-endpoint exponential bound. The tail uses \(h(t)\leq t\) and \(\Theta(t)-1<5e^{-\pi t}\). Thus

\[
 \begin{split}
 A_1\leq U_1:={}&\delta\sum_{j=1}^{N}h(t_j)
 \left(4e^{-at_{j-1}}+4e^{-2at_{j-1}}+5e^{-4at_{j-1}}\right)\\
 &+5e^{-5a}\left(\frac5a+\frac1{a^2}\right).
 \end{split}
\]

The last term is exactly \(5\int_5^\infty t e^{-at}\,dt\). These are rigorous upper and lower sums, so no unproved quadrature error estimate is involved.

## 4. Exact evaluation certificate

The program evaluates a rational lower enclosure for \(L_0\), and a rational upper enclosure for \(U_1\). The output is

\[
 L_0\geq
 \ell:=\frac{12423445322066895746886219}
 {250000000000000000000000000}
 >\frac{31}{625},
\]

and

\[
 U_1\leq
 u:=\frac{46736993285370540811182906409}
 {9945800000000000000000000000000}
 <\frac3{625}.
\]

The rational tail enclosure included in \(u\) is

\[
 \frac{796094534088727962433}
 {621612500000000000000000000}.
\]

The comparisons to \(31/625\) and \(3/625\) are exact cross-multiplications, performed by `Fraction`; the program asserts them. Combining these enclosures with Section 3 proves the two required integral bounds, and hence the theorem.

Every transcendental evaluation is enclosed as follows:

- All interval endpoints, the two bounds for \(\pi\), and the arithmetic inputs are rational.
- To bound \(e^{-x}\), set \(v=x/128\). Every requested argument satisfies \(0\leq x\leq64\), so \(0\leq v\leq1/2\). The degree-15 alternating Taylor sum bounds \(e^{-v}\) below, and the degree-16 sum bounds it above. Their errors are bounded respectively by \(v^{16}/16!\) and \(v^{17}/17!\). The program computes both sums exactly as fractions.
- With \(S=10^{24}\), the lower and upper bounds are rounded outward to integers divided by \(S\). Seven squarings recover an enclosure for \(e^{-x}\). Each lower square is rounded down and each upper square up, retaining valid bounds by monotonicity on the positive real axis.
- Grid exponentials are generated from the starting interval and the constant-step interval by multiplication, rounded outward each time. Accumulated rounding remains enclosed at every step.
- For a rational endpoint \(t\), the integer square-root operation gives exactly \(\lfloor S\sqrt t\rfloor\). Its increment, when necessary, gives \(\lceil S\sqrt t\rceil\). These enclose the reciprocal square root and \(h(t)\) in the required directions.
- All products, sums, and the integrated tail use exact integers or fractions, with explicitly directed rounding where a fixed denominator is retained.

The script has no numerical-analysis dependency and makes no call to a floating-point exponential, logarithm, square root, or value of \(\pi\). The sole mathematical constant input is the stated classical rational inequality for \(\pi\).

## 5. Concise manuscript-ready proof

```tex
\begin{proposition}[Certified degree-two Jensen inequality]
For the positive Gaussian theta kernel, let
$M_k=\int_0^\infty\Phi(u)u^{2k}\,du$.
Then $3M_1^2-M_0M_2>3\cdot10^{-6}$.
Consequently $J_2$ has two distinct negative real zeros and
$\mathsf H_2$ is positive definite.
\end{proposition}
\begin{proof}
Put $A_k=\int_0^\infty W(u)u^{2k}\,du$.
Integration by parts gives
$M_0=1/4-A_0/8$, $M_1=A_0-A_1/8$, and
$M_2=6A_1-A_2/8$.
The accompanying exact integer/rational certificate proves
$A_0>31/625$ and $A_1<3/625$ as follows.
For $t\ge1$, with $q=e^{-\pi t}<1/20$,
$4q+4q^2\le\Theta(t)-1\le4q+4q^2+5q^4$, and also
$\Theta(t)-1<5q$.
Use $223/71<\pi<22/7$ and a mesh of size $1/1000$ on $[1,5]$.
A decreasing right-endpoint sum bounds $A_0$ below.
For $A_1$, use $(\log t)^2t^{-1/2}\le h(t)=(t-1)^2t^{-3/2}$;
$h$ is increasing, so use its right endpoint and the exponentials'
left endpoints on each interval. The remaining tail is at most
$5e^{-5a}(5/a+1/a^2)$, where $a=223/71$.
All exponentials are enclosed by alternating Taylor polynomials of
degrees 15 and 16 after division of their arguments by 128, followed
by seven outward-rounded squarings. Integer square roots enclose
all other irrational terms. The resulting exact rational bounds are
\[
 A_0\ge\frac{12423445322066895746886219}
 {250000000000000000000000000}>\frac{31}{625},\qquad
 A_1\le\frac{46736993285370540811182906409}
 {9945800000000000000000000000000}<\frac3{625}.
\]
Thus $M_0<1/4$, $M_1>49/1000$, and $M_2<18/625$, giving
\[
 3M_1^2-M_0M_2>
 3(49/1000)^2-\tfrac14(18/625)=3\cdot10^{-6}.
\]
The discriminant of $J_2=M_0+M_1x+(M_2/12)x^2$ is positive.
All coefficients are positive, so both real zeros are negative.
\end{proof}
```

## 6. Audit of revised article Sections 6 and 7

The positive-kernel formula, integrations by parts, growth bound, and strict moment-matrix positivity are correct. The square-root change of variable produces a single-valued entire function of order at most one-half with the stated positive coefficients. The Jensen normalization and the monic coefficients \(b_k=a_{d-k}/(k!a_d)\) are correct. The locally uniform Jensen limit and the reverse implication through genus-zero products are valid. The Hermite/Newton-sum matrix criterion, including repeated roots and the interpolation proof for nonreal pairs, is correct.

No substantive mathematical correction was found in those sections. Their discussion can now be strengthened by replacing the status of the first nontrivial inequality with the proved proposition above. The all-degree claim remains unresolved: positivity of \(\mathsf H_2\), or any finite collection of matrices, does not prove positivity of \(\mathsf H_d\) for every \(d\).
