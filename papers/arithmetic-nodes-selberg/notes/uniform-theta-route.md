# Uniform Gaussian theta concavity and every shifted degree-two Jensen inequality

Date: 2026-09-17. This note establishes a uniform theorem: the actual Gaussian theta kernel satisfies strict logarithmic concavity after the square-root change of variable. Consequently **every shifted degree-two Jensen polynomial is hyperbolic**, with distinct negative roots. This does not establish all degrees or the critical-line theorem.

The proof combines an analytic estimate on the infinite interval with an exact rational interval certificate covering a compact interval. Files:

- [Exact certificate program](../scripts/check_uniform_theta_concavity.py).
- [Exact certificate output](../results/uniform-theta-concavity.json).

The program uses only Python standard-library integers and fractions. It does not use floating-point arithmetic or a numerical transcendental-function library. Run `python3 scripts/check_uniform_theta_concavity.py` from the paper folder.

## 1. Uniform statement and the exact differential inequality

Let

\[
 \Phi(u)=\frac12 e^{u/2}\sum_{n\ge1}r_2(n)(\pi ne^u)(\pi ne^u-2)e^{-\pi ne^u},
 \qquad u\ge0,
\]

as in the revised article, and put

\[
 L(u)=\log\Phi(u),\qquad V(v)=\Phi(\sqrt v),\qquad
 Q(u)=L'(u)-uL''(u).
\]

For \(u>0\), direct differentiation gives

\[
 \boxed{\ \left.\frac{d^2}{dv^2}\log V(v)\right|_{v=u^2}
 =-\frac{Q(u)}{4u^3}.\ }
\]

**Theorem 1.** For every \(u>0\), \(Q(u)>0\). Thus \(V\) is strictly logarithmically concave on \((0,\infty)\).

The proof below supplies explicit bounds:

\[
 Q(u)>\begin{cases}
 (14/3)u^3,&0<u\le1/10,\\
 7/2500,&1/10\le u\le1,\\
 (39/100)u,&u\ge1.
 \end{cases}
\]

The overlaps at endpoints cause no problem: more than one valid bound can hold.

## 2. Analytic proof on the infinite interval u >= 1

Write \(y=\pi e^u\), and isolate the \(n=1\) summand:

\[
 \Phi(u)=\phi_1(u)(1+R(u)),\qquad
 \phi_1(u)=2e^{u/2}y(y-2)e^{-y}.
\]

For \(L_1=\log\phi_1\),

\[
 L_1'=\frac52+\frac2{y-2}-y,
 \qquad L_1''=-y-\frac{2y}{(y-2)^2}.
\]

Consequently, when \(u\ge1\),

\[
 Q_1=L_1'-uL_1''
 =y(u-1)+\frac52+\frac2{y-2}+\frac{2uy}{(y-2)^2}
 >\frac52u.
\]

Here \(y>8\): \(\pi>3\) and \(e>8/3\). Also \(e^{-y}<1/2000\), since \((8/3)^8>2000\). The inequality \(e>8/3\) follows already from the first five terms of its exponential series.

The relative tail has the exact form

\[
 R(u)=\sum_{n\ge2}c_nA_n(y)e^{-(n-1)y},\quad
 c_n=\frac{r_2(n)}4\le n,\quad
 A_n(y)=n^2+\frac{2n(n-1)}{y-2}.
\]

The elementary count \(r_2(n)\le4n\) suffices: at most \(2\lfloor\sqrt n\rfloor+1\) first coordinates occur and at most two second coordinates correspond to each; the resulting bound is at most \(4n\) for \(n\ge2\).

For \(y\ge8\),

\[
 A_n\le\frac43n^2,\qquad |A_n'|\le\frac1{18}n^2,
 \qquad |A_n''|\le\frac1{54}n^2.
\]

Let \(k=n-1\). Using \(d/du=y\,d/dy\), then the monotonicity of \(y^j e^{-ky}\) for \(y\ge8\), \(j\le2\), gives

\[
 |R'|\le\sum_{n\ge2}n^3\left(\frac49+\frac{32}3 k\right)e^{-8k}
 \le12\sum_{n\ge2}n^4\left(\frac1{2000}\right)^{n-1},
\]

and

\[
 |R''|\le\sum_{n\ge2}n^3\left(\frac{44}{27}+\frac{160}{9}k+
 \frac{256}3 k^2\right)e^{-8k}
 \le95\sum_{n\ge2}n^5\left(\frac1{2000}\right)^{n-1}.
\]

For \(n\ge2\), successive terms of the final sums have ratios at most \((3/2)^4/2000\) and \((3/2)^5/2000\), respectively. Therefore

\[
 |R'|\le\frac{3072}{31919}<\frac1{10},\qquad
 |R''|\le\frac{97280}{63757}<2.
\]

The two rational upper bounds are also checked by the certificate program. Since \(R\ge0\), for \(B=\log(1+R)\),

\[
 |B'|<\frac1{10},\qquad
 |B''|\le |R''|+(R')^2<\frac{201}{100}.
\]

It follows that

\[
 Q=Q_1+B'-uB''
 >\frac52u-\frac1{10}-\frac{201}{100}u
 \ge\frac{39}{100}u>0.
\]

This proves the entire infinite tail without testing individual points.

## 3. Exact certification on the compact interval

### 3.1 Derivative polynomials and the infinite theta remainder

Set

\[
 S(y)=\sum_{n\ge1}r_2(n)P_0(ny)e^{-ny},\qquad P_0(x)=x^2-2x,
\]

so \(L(u)=-\log2+u/2+\log S(\pi e^u)\). Define

\[
 P_{j+1}(x)=xP_j'(x)-xP_j(x),\qquad
 S_j(y)=\sum_{n\ge1}r_2(n)P_j(ny)e^{-ny}.
\]

Then \(S_j=(y\,d/dy)^jS\). The needed polynomials are

\[
\begin{aligned}
 P_0&=x^2-2x,\\
 P_1&=-x^3+4x^2-2x,\\
 P_2&=x^4-7x^3+10x^2-2x,\\
 P_3&=-x^5+11x^4-31x^3+22x^2-2x,\\
 P_4&=x^6-16x^5+75x^4-115x^3+46x^2-2x.
\end{aligned}
\]

Their sums of absolute coefficients are \(C_j=3,7,20,67,255\). For \(x\ge1\), \(|P_j(x)|\le C_jx^{j+2}\).

The program retains \(n\le20\). Uniformly for \(u\ge0\), the absolute omitted tail in \(S_j\), for \(0\le j\le4\), is at most

\[
 \boxed{\ T_j=\frac{40}{9}C_j3^{j+2}\frac{21^{j+3}}{20^{21}}.\ }
\]

To prove this, use \(r_2(n)\le4n\), \(y\ge\pi>3\), and the fact that \(x^{j+2}e^{-x}\) decreases for \(x\ge j+2\). For \(n\ge21\),

\[
 r_2(n)|P_j(ny)|e^{-ny}
 \le4C_j3^{j+2}n^{j+3}e^{-3n}
 <4C_j3^{j+2}n^{j+3}20^{-n}.
\]

Here \(e^3>20\), as proved in the degree-two note by a finite Taylor sum. The ratio of successive majorant terms is at most \((22/21)^7/20<1/10\); summing a geometric series gives \(T_j\). Thus the finite computation includes an explicit bound for every omitted theta term and every needed derivative.

### 3.2 Quantities enclosed on every interval

Put \(r_j=S_j/S_0\). The certificate encloses

\[
 Q(u)=\frac12+r_1-u(r_2-r_1^2)
\]

and

\[
 L''''(u)=r_4-4r_3r_1-3r_2^2+12r_2r_1^2-6r_1^4.
\]

All evaluations use interval arithmetic and include the tails \([-T_j,T_j]\). Positivity of the lower bound for \(S_0\) is explicitly asserted before division.

The mesh consists of **intervals**, not sample points: \([j/10000,(j+1)/10000]\). On the first 1,000 intervals, covering \([0,1/10]\), the exact upper bound for \(L''''\) is at most

\[
 \frac{-140225521092860281964686913945727799709996}{10^{40}}<-14.
\]

On the remaining 9,000 intervals, covering \([1/10,1]\), the exact lower bound for \(Q\) is at least

\[
 \frac{28480478777404368720440593320856756750}{10^{40}}>\frac7{2500}.
\]

The script asserts both strict rational comparisons.

### 3.3 The vanishing at the origin is handled analytically

Theta symmetry implies

\[
 W(-u)=W(u)+2\sinh(u/2).
\]

Applying \((D^2-1/4)/2\) annihilates the last term, so \(\Phi\), and hence \(L\) near zero, is even. Thus \(L'(0)=L'''(0)=0\).

The interval certificate proves \(L''''<-14\) throughout \([0,1/10]\), so

\[
 L'''(u)<-14u,\quad Q'(u)=-uL'''(u)>14u^2,
 \quad Q(u)>\frac{14}3u^3\quad(0<u\le1/10).
\]

No division of a rounded near-zero quantity is used.

### 3.4 Transcendental and rounding guarantees

The arithmetic scale is \(10^{40}\). Every multiplication, division, and interval endpoint is rounded outward using integer floor or ceiling operations.

The interval for \(\pi\) is derived from Machin's identity

\[
 \pi=16\arctan(1/5)-4\arctan(1/239).
\]

Each arctangent is bounded by its alternating Taylor sums ending at indices 31 and 32. The identity itself follows from the tangent addition formula and the quadrant: \(\tan(4\arctan(1/5)-\arctan(1/239))=1\). Thus no decimal value of \(\pi\) is assumed.

For exponentials, every input interval lies in \([0,256]\). Divide by 512, bound \(e^{-x/512}\) by the degree-19 and degree-20 alternating Taylor polynomials, then square nine times. The Taylor remainder is bounded by the first omitted term because the reduced argument is in \([0,1/2]\). Interval polynomial evaluation encloses every point of the input interval. Taking reciprocals of the positive enclosure for \(e^{-u}\) gives \(e^u\). The implementation asserts the required domain and positivity conditions.

This completes the exact compact-interval certificate and, with Section 2, proves Theorem 1.

## 4. Uniform moment consequence: every shift, degree two

**Theorem 2.** For every integer \(n\ge1\),

\[
 \boxed{\ \frac{M_{n-1}M_{n+1}}{M_n^2}
 <\frac{2n+1}{2n-1},\qquad M_n=\int_0^\infty\Phi(u)u^{2n}\,du.\ }
\]

Equivalently, \(\gamma_n=n!M_n/(2n)!\) obeys \(\gamma_n^2>\gamma_{n-1}\gamma_{n+1}\) for every \(n\ge1\). Hence every shifted degree-two polynomial

\[
 J^{2,n}(x)=\gamma_n+2\gamma_{n+1}x+\gamma_{n+2}x^2,
 \qquad n\ge0,
\]

has two distinct negative real roots.

**Proof.** Set \(I_p=\int_0^\infty v^{p-1}V(v)\,dv\), so \(M_n=I_{n+1/2}/2\). Let \(q(v)=-V'(v)/V(v)\). Theorem 1 says \(q'(v)>0\).

For \(p>1\), integrate by parts, with vanishing boundary terms at zero and infinity:

\[
 \int_0^\infty v^{p-1}q(v)V(v)\,dv=(p-1)I_{p-1},\qquad
 \int_0^\infty v^pq(v)V(v)\,dv=pI_p.
\]

Under the probability density \(v^{p-1}V(v)/I_p\), strict monotonicity of both \(v\) and \(q(v)\) implies strictly positive covariance. This follows directly by writing twice the covariance as the double integral of \((v-w)(q(v)-q(w))\), whose integrand is positive off the diagonal. Hence

\[
 p=\mathbb E[vq(v)]>
 \mathbb E[v]\mathbb E[q(v)]
 =(p-1)\frac{I_{p+1}I_{p-1}}{I_p^2}.
\]

Set \(p=n+1/2\). The factorial conversion gives

\[
 \frac{\gamma_{n-1}\gamma_{n+1}}{\gamma_n^2}
 =\frac{2n-1}{2n+1}\frac{M_{n-1}M_{n+1}}{M_n^2}<1.
\]

The quadratic discriminants are strictly positive, and all coefficients are positive. This proves the final assertion. \(\square\)

The classical use of kernel concavity for Turán inequalities has a primary precedent in [Csordas, Norfolk, and Varga, *The Riemann Hypothesis and the Turán Inequalities* (1986)](https://www.math.kent.edu/~varga/pub/paper_157.pdf). That paper treats the Riemann kernel. The Gaussian-kernel proof here is supplied explicitly instead of transferring a result between different kernels.

## 5. Complete monotonicity and the two different PF-infinity questions

Strict log-concavity does not establish all-order total positivity.

First, \(V\) is **not completely monotone**. A positive completely monotone function is a Laplace transform of a positive measure and is log-convex: Cauchy–Schwarz applied to that Laplace representation gives \(VV''-(V')^2\ge0\). Theorem 1 gives the opposite strict inequality. Thus complete monotonicity of \(V\) is unavailable as a stronger route.

Second, consider the coefficient sequence \(a_n=M_n/(2n)!\), with \(a_n=0\) for \(n<0\). The PF-infinity condition is that every minor of the Toeplitz matrix \((a_{i-j})_{i,j\ge0}\) is nonnegative. [Edrei's primary characterization](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7CC0A2ADBCB2ADF112F737EDE229766C/S0008414X00043741a.pdf/proof_of_a_conjecture_of_schoenberg_on_the_generating_function_of_a_totally_positive_sequence.pdf) shows, in our entire order-less-than-one case, that this is equivalent to

\[
 G(w)=a_0\prod_j(1+\alpha_jw),\qquad
 \alpha_j\ge0,\qquad\sum_j\alpha_j<\infty.
\]

Indeed, entire continuation excludes the positive-pole denominator in the general characterization, and the growth bound excludes its nonconstant exponential factor. Thus proving this coefficient PF-infinity condition would prove all-degree Jensen hyperbolicity. It is an equivalent unproved reformulation of the desired zero theorem, not a consequence of Theorem 1 or Theorem 2.

Third, the continuous convolution kernel \(\Phi(x-y)\), with \(\Phi\) extended evenly, is a different object. It **cannot** be a PF-infinity function. [Schoenberg's primary theorem](https://sites.stat.washington.edu/jaw/COURSES/580s/581/HO/Schoenberg-50.ASMATHSzeged.pdf) makes its bilateral Laplace transform the reciprocal of a Laguerre–Pólya entire function. Here that transform is \(B(s)=2F(is)\), an even entire function of order at most one. If \(B=1/\Psi\), analytic continuation gives \(B\Psi=1\) everywhere. Hence \(\Psi\) has no zeros and its canonical form is \(c e^{-\alpha s^2-\beta s}\). Evenness and the order bound force \(\alpha=\beta=0\), so \(B\) would be constant, contradicting \(B''(0)=2M_1>0\).

These distinctions prevent an invalid switch between moment-matrix positivity, Toeplitz total positivity, and convolution-kernel total positivity.

## 6. Scope of the progress

The new result is uniform in the shift: no exceptional shift remains for degree two. The proof does not rely on any zeta-zero locations. Its finite certificate verifies a differential inequality on entire intervals and includes the omitted infinite theta tails; the resulting covariance theorem then covers infinitely many moment inequalities.

The all-degree Jensen/Hermite condition remains open in this construction. Theorem 2 does not prove degrees three and above, and must not be presented as a proof of RH or of the Gaussian critical-line target. A corrected paper can add the strict square-root log-concavity theorem and the all-shift degree-two theorem as unconditional, computationally certified progress.
