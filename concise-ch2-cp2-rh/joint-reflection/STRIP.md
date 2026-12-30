# What a strip zero supplies to the two faces

Work in ordinary complex coordinates with \(0<\sigma=\Re s<1\). The internal [joint proof](README.md) uses no analytic function. This external calculation begins with the alternating series in the strip and uses only convergent integrals. It identifies both entries at any proposed zero and gives the radius estimate directly.

## One forced remainder

The [unit rows](../zeta-axis/README.md) are indexed by the successive integers. Write \(r_2(n)=n\bmod 2\) and \(\{x\}=x-\lfloor x\rfloor\). The external zero test is

\[
0=\sum_{n\ge 1}r_2(n)\big(n^{-s}-(n+1)^{-s}\big).
\]

This is the alternating series grouped into adjacent pairs. Its equivalence to \(\zeta(s)=0\) follows from [DLMF 25.2.3](https://dlmf.nist.gov/25.2.E3), since \(|2^{1-s}|>1\). The differences are absolutely summable by integration of \(s x^{-s-1}\) over the unit intervals.

For \(x\ge 1\), \(r_2(\lfloor x\rfloor)=2\{x/2\}-\{x\}\). Set

\[
F(s)=\int_1^\infty \{x\}x^{-s-1}\,dx.
\]

Divide the paired series by \(s\). In the term with \(2\{x/2\}\), integrate first from 1 to 2, then substitute \(x=2u\) above 2. The zero test becomes

\[
0=\int_1^2 x^{-s}\,dx+(2^{1-s}-1)F(s)
  =(2^{1-s}-1)\left(\frac1{1-s}+F(s)\right).
\]

Let \(P(x)=\{x\}(1-\{x\})/2\). On each unit interval, \(\{x\}=1/2-P'(x)\) in the interior and \(P\) vanishes at both endpoints. Consequently

\[
F(s)=\frac{1}{2s}-(s+1)I(s),\qquad
I(s)=\int_1^\infty P(x)x^{-s-2}\,dx .
\]

After cancellation of \(s+1\), every step is reversible in the open strip. For \(d=2s-1,\ z=d^2\), we obtain

\[
\boxed{\zeta(s)=0\quad\Longleftrightarrow\quad
2s(1-s)I(s)=1\quad\Longleftrightarrow\quad (1-z)I(s)=2.}
\]

## Radius and both entries

As \(0\le P(x)\le 1/8\), a zero satisfies \(|I(s)|\le 1/[8(\sigma+1)]\). Hence

\[
|1-z|\ge16(\sigma+1),\qquad
m=|d|^2=|z|\ge16(\sigma+1)-1>15 .
\]

In particular \(1-z\ne0\), and the formula for each face at the **same** ordered pair \((d,\bar d)\) is forced at that zero.

\[
K=(1+z)^3=8(1-I(s)^{-1})^3,\qquad
L=(1-z)^{-3}=\frac{I(s)^3}{8}.
\]

The [joint sum](RHJointSum.lean) in these coordinates is \(K+L^{-1}=2+6z^2\). Put \(H=d+\bar d\), \(J=d-\bar d\). Its difference from its conjugate factors as

\[
6(z+\bar z)(z-\bar z)=6(|H|^2-2m)JH.
\]

Since \(|H|^2<4\) and \(m>15\), the first factor is strictly negative and \(J\ne0\). Thus reality of the sum forces \(H=0\). Equivalently, \(z\) is real, or \(I(s)\) is real by the boxed identity. Each also follows from \(H=0\).

## The unproved step

The remaining question is whether \((1-z)I(s)=2\) forces \(I(s)=I(\bar s)\) throughout the strip. Positivity of \(P\) bounds the modulus of its transform. Conjugation gives \(I(\bar s)=\overline{I(s)}\). Neither calculation sets the imaginary part to zero. The proof would need to derive that equality from the arithmetic of the remainder or another already established restriction. Supplying it as an input at every zero would assume the line conclusion.

The external comparison uses the ordinary complex realization of the formulas. It does not assert that the closed Lean example represents every complex parameter, or that the choice of Mellin evaluation follows uniquely from the datum.
