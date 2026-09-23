# Uniform kernel investigation: a fully explicit obstruction

Date: 2026-09-17. This note investigates whether the proved strict square-root
log-concavity of the Gaussian theta density can establish the remaining uniform
Hankel positivity. It cannot by itself, even together with several further
properties that the arithmetic kernel enjoys. The counterexample below is an
everywhere positive, even, analytic, decreasing density with double-exponential
decay. Its transformed entire function has order exactly one-half and positive
coefficients, and every shifted degree-two Jensen polynomial is strictly
hyperbolic. Nevertheless, its shifted two-by-two logarithmic Hankel matrix is
indefinite. All numerical inequalities used here are certified with exact
integer and rational arithmetic.

This is a counterexample to a proposed *general deduction*, not a counterexample
to the Gaussian zeta conjecture. It shows why the remaining proof must use more
of the particular arithmetic density than its established concavity and decay.

## 1. The explicit density

Set

\[
 \delta=10^{-14},\qquad
 p(v)=1+\frac v5+\frac{v^2}{50},\qquad
 \phi_\delta(u)=e^{-u^2-\delta(\cosh u-1)}p(u^2).
\tag{1}
\]

This density is even, analytic, and positive for every real u. It and all its
derivatives decrease faster than every exponential as |u| tends to infinity.
In fact its logarithm is asymptotic to minus delta times exp(|u|)/2.

Let V(v)=phi_delta(sqrt(v)) and D(v)=v^2+10v+50. Direct differentiation gives

\[
 (\log p)'(v)=\frac{2(v+5)}{D(v)},\qquad
 (\log p)''(v)=-\frac{2v(v+10)}{D(v)^2}.
\tag{2}
\]

The entire power series

\[
 g(v)=\cosh\sqrt v=\sum_{k\ge0}\frac{v^k}{(2k)!}
\]

has g''(v)>0 on [0,infinity), including g''(0)=1/12. Consequently

\[
 \boxed{(\log V)''(v)
 =-\delta g''(v)-\frac{2v(v+10)}{D(v)^2}<0.}
\tag{3}
\]

Thus the square-root logarithmic concavity is strict even at the origin.
There are also stronger elementary shape properties. Since
(log p)'(v)<=1/5 and (log p)''(v)<=0 for v>=0,

\[
 (\log\phi_\delta)'(u)<-\frac85u\quad(u>0),\qquad
 (\log\phi_\delta)''(u)<-\frac85\quad(u\ge0).
\tag{4}
\]

The first inequality also has the additional negative term -delta sinh u;
the second has -delta cosh u. The density is strictly decreasing on the
positive half-line and strictly log-concave in u itself. For L=log phi_delta,
equation (3) is precisely L'(u)-uL''(u)>0 for u>0.

## 2. The entire transform has the required order and quadratic inequalities

Define, with a harmless constant normalization,

\[
 G_\delta(w)=\frac2{\sqrt\pi}\int_0^\infty
 \phi_\delta(u)\cosh(u\sqrt w)\,du
 =\sum_{n\ge0}a_n(\delta)w^n.
\tag{5}
\]

The square root is interpreted by the entire cosh power series. Every
a_n(delta)>0. Double-exponential decay permits integration and differentiation
uniformly on compact w sets.

For R>=1 put r=sqrt(R). A constant C independent of R gives

\[
 \max_{|w|\le R}|G_\delta(w)|
 \le C\int_0^\infty e^{ru-\delta e^u/2}\,du
 \le C(2/\delta)^r\Gamma(r).
\tag{6}
\]

For example, the first bound follows from boundedness of
exp(-u^2)p(u^2) and cosh u>=exp(u)/2; the second follows by t=exp(u),
then enlarging the t integral from [1,infinity) to [0,infinity).
The elementary gamma bound log Gamma(r)=O(r log r) also follows by maximizing
t^(r-1)exp(-t/2) before integrating the remaining exp(-t/2).
Thus log M(R)=O(sqrt(R)log R), giving order at most one-half.
Integrating (5) on [1,2] gives G_delta(R)>=c exp(sqrt(R)) with c>0,
so the order is exactly one-half.

The covariance proof in `uniform-theta-route.md`, Section 4, uses only
strict concavity (3), positivity, and integration by parts with the indicated
decay. It therefore applies unchanged here. With gamma_n=n!a_n(delta),

\[
 \gamma_n^2>\gamma_{n-1}\gamma_{n+1}\quad(n\ge1).
\tag{7}
\]

Every shifted quadratic Jensen polynomial has two distinct negative roots.
No higher-degree conclusion follows from this fact.

## 3. Why this density was chosen

At delta=0, Gaussian integration gives the exact formula

\[
 G_0(w)=e^{w/4}\frac{w^2+52w+892}{800}.
\tag{8}
\]

The polynomial roots are -26 plus or minus 6i sqrt(6). Thus this preliminary
example already has nonreal zeros, but its entire order is one. The factor
exp[-delta(cosh u-1)] repairs the order and tail while making the square-root
concavity strict and perturbing each of the needed moments by an explicitly
small amount.

Write G_delta'/G_delta=sum_n (-1)^n c_n(delta)w^n near zero. At delta=0,
the nonconstant logarithmic coefficients of the polynomial in (8) are sums of
powers of two conjugate inverse roots. If their sum is s=52/892 and product
is q=1/892, then

\[
 c_1=s^2-2q,\quad c_2=s^3-3qs,\quad
 c_3=s^4-4qs^2+2q^2,
\]

and

\[
 c_1(0)c_3(0)-c_2(0)^2
 =q^2(s^2-4q)=-\frac{864}{892^4}<0.
\tag{9}
\]

The constant 1/4 in the logarithmic derivative of exp(w/4) affects c_0
only, and hence does not affect this determinant.

## 4. Exact perturbation bounds and certificate

For x>=0, 0<=1-exp(-x)<=x. Also

\[
 \cosh u\le e^{u^2/2}\quad(u\in\mathbb R),
\tag{10}
\]

because (2k)!>=2^k k! and the power series have nonnegative terms.
Consequently

\[
 0\le\phi_0(u)-\phi_\delta(u)
 \le\delta e^{-u^2/2}p(u^2).
\tag{11}
\]

The normalized Gaussian moments give entirely rational coefficient enclosures:

\[
 g_n-\delta h_n\le a_n(\delta)\le g_n,
\tag{12}
\]

where

\[
 g_n=\frac1{4^n n!}
 \left(1+\frac{2n+1}{10}
 +\frac{(2n+1)(2n+3)}{200}\right),
\]

\[
 h_n=\frac3{2^{n+1}n!}
 \left(1+\frac{2n+1}{5}
 +\frac{(2n+1)(2n+3)}{50}\right).
\tag{13}
\]

The factor 3/2 in h_n is a strict rational upper bound for sqrt(2),
which is the normalization change from exp(-u^2) to exp(-u^2/2).
Using n=0,...,4 suffices. The exact coefficient division recurrence is

\[
 r_n=\frac{(n+1)a_{n+1}-\sum_{k=1}^n a_k r_{n-k}}{a_0},
 \qquad c_n=(-1)^n r_n.
\tag{14}
\]

The program `scripts/check_uniform_kernel_counterexample.py` performs (12)--(14)
using Python integers and `Fraction`, taking the full interval product at
every multiplication and checking positivity of every divisor. It asserts
the exact rational inequalities

\[
 c_3(\delta)<-\frac{117}{10^8}<0,
\]

\[
 \boxed{-\frac{137}{10^{11}}
 <c_1(\delta)c_3(\delta)-c_2(\delta)^2
 <-\frac{136}{10^{11}}<0.}
\tag{15}
\]

No transcendental-function evaluation, quadrature, floating-point arithmetic,
or unproved zero-location claim enters the certificate. Run it from the paper
directory with `python3 scripts/check_uniform_kernel_counterexample.py`.
Its output is recorded in `results/uniform-kernel-counterexample.json`.

Equation (15) makes B_2^(1) indefinite. It cannot equal E*E on any positive
Hilbert space. It also certifies that G_delta has nonreal zeros: if every zero
were negative, its order-less-than-one canonical product would make every
c_n a sum of positive inverse powers, contradicting c_3<0. Positive
coefficients exclude nonnegative real zeros.

## 5. Consequence for the arithmetic proof

The simultaneous properties below therefore do not imply uniform positivity:

- even, positive, analytic density, decreasing on the positive half-line;
- strict log-concavity in u and in u squared after the square-root change;
- double-exponential decay and transformed entire order exactly one-half;
- positive coefficients and strict hyperbolicity of every shifted quadratic.

These properties permit all the previously established quadratic adjoint
factors, but they do not permit the all-size logarithmic factors. In this
example the obstruction already occurs at a shifted two-by-two matrix.

The exact numerator kernels derived in `adjoint-kernel-route.md` remain valid
for this density as well. Hence a purported factorization obtained from those
formulas using only the properties listed above would yield a Gram matrix
contradicting (15). A proof for the Gaussian arithmetic density must establish
additional arithmetic correlations, a stronger all-degree inequality, or a
different independent spectral identity. The present argument supplies no
such identity and does not close the Gaussian critical-line theorem.
