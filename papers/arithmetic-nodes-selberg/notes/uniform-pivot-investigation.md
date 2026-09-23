# Uniform pivots: exact extension formula and a strict-concavity obstruction

Date: 2026-09-17. This note does not prove the missing all-dimension positivity for the Gaussian theta coefficients. It identifies the new coefficient in each Schur step and proves that all of the previously established general kernel properties, including strict square-root logarithmic concavity, do not by themselves imply that positivity.

## 1. The arithmetic Schur step is an actual new inequality

Write

\[
 G(w)=\sum_{n\ge0}a_nw^n,\qquad a_0>0,\qquad
 \frac{G'(w)}{G(w)}=\sum_{n\ge0}(-1)^nc_nw^n.
\]

Coefficient comparison gives, unconditionally,

\[
 c_n=(-1)^n\frac{n+1}{a_0}a_{n+1}
       +P_n(a_0,a_1,\ldots,a_n),
\]

where P_n is a real rational expression with denominator a power of a_0. This follows by induction from the manuscript's logarithmic derivative recursion.

Fix epsilon in {0,1}. Suppose the d by d block B_d=(c_{i+j+epsilon}) is positive definite. The next block is

\[
 B_{d+1}=\begin{pmatrix}B_d&b_d\\b_d^{\mathsf T}&c_{2d+\epsilon}\end{pmatrix},
 \qquad b_d=(c_{d+\epsilon},\ldots,c_{2d-1+\epsilon})^{\mathsf T}.
\]

Completing the square proves that its new pivot is exactly

\[
 h_d^{(\epsilon)}=c_{2d+\epsilon}-b_d^{\mathsf T}B_d^{-1}b_d.
\]

The block and the column depend only on a_0 through a_(2d+epsilon). Consequently, with those coefficients fixed,

\[
 \boxed{\quad h_d^{(\epsilon)}
 =(-1)^\epsilon\frac{2d+\epsilon+1}{a_0}a_{2d+\epsilon+1}
   +H_{d,\epsilon}(a_0,\ldots,a_{2d+\epsilon}).\quad}
\]

In particular, the next extension after the certified three-dimensional blocks involves a_7 with positive slope for epsilon=0, and a_8 with negative slope for epsilon=1. The positivity of individual Taylor coefficients cannot establish both inequalities by itself. In the actual theta problem those Taylor coefficients are fixed integrals, so this observation is a sensitivity identity, not permission to vary them independently.

There is also a polynomial interpretation without assuming a measure. Define L(x^n)=c_(n+epsilon), and let

\[
 p_d(x)=x^d-(1,x,\ldots,x^{d-1})B_d^{-1}b_d.
\]

Then L(x^k p_d)=0 for k<d, and direct expansion gives

\[
 h_d^{(\epsilon)}=L(p_d^2).
\]

The known positive block only gives L(q^2)>0 for nonzero q of degree less than d. It supplies no sign for this new monic polynomial. Describing h_d as an orthogonal-polynomial norm is therefore conditional: calling L a positive measure or a Hilbert inner product on all polynomials at this stage would assume the missing result.

Likewise a real formal three-term recurrence has the coefficient beta_d=h_d/h_(d-1). Positive beta_d is the same new pivot obligation. A continued fraction records these signs; it does not prove them.

## 2. A fully explicit smooth counterexample to the concavity shortcut

**Proposition.** There is a positive, smooth, even density Phi with decay faster than every exponential such that:

1. V(v)=Phi(sqrt(v)) is strictly logarithmically concave on the whole positive half-line.
2. G(w)=integral_0^infinity Phi(u) cosh(u sqrt(w)) du is entire of exact order one-half and has strictly positive Taylor coefficients.
3. Every shifted quadratic Jensen polynomial of G has two distinct negative real roots.
4. Its logarithmic coefficient c_2 is negative. In particular its unshifted 2 by 2 Hankel block is indefinite.

An explicit choice is

\[
 \boxed{\quad m=10^{24},\qquad
 \Phi_m(u)=\exp\{-4u^2-u^4/m-\exp(m(u^2-1))\}.\quad}
\]

Thus the general properties already proved for the arithmetic theta density do not imply the all-dimension Hankel criterion. This counterexample is not a counterexample to the Gaussian zeta conjecture; its density is different.

### 2.1 The limiting density has a strictly negative coefficient

Start with Phi_0(u)=exp(-4u^2) for 0<=u<=1 and zero otherwise. Let

\[
 M_j=\int_0^1u^{2j}e^{-4u^2}\,du,\qquad x=e^{-4}/M_0.
\]

Integration by parts gives 8 M_j=(2j-1)M_(j-1)-exp(-4) for j>=1. The normalized moments m_j=M_j/M_0 consequently satisfy

\[
 m_1=\frac{1-x}{8},\qquad
 m_2=\frac{3-11x}{64},\qquad
 m_3=\frac{15-119x}{512}.
\]

For an arbitrary positive density, the logarithmic coefficient in question is

\[
 c_2=\frac{M_3}{240M_0}
     -\frac{M_1M_2}{16M_0^2}
     +\frac{M_1^3}{8M_0^3}.
\]

Substitution of the three expressions above yields the exact identity

\[
 c_2=\frac{x(1-75x-30x^2)}{122880}.
\]

Since M_0<1 and e<11/4, we have x>256/14641>1/75. The estimate for e is elementary: the tail starting at 1/4! is at most (1/24)/(1-1/5)=5/96, so e<=8/3+5/96=87/32<11/4. Therefore

\[
 c_2< -\frac{(256/14641)(75\cdot256/14641-1)}{122880}
 =-\frac{4559}{102892262880}<-\frac1{25000000}.
\]

This proof uses no numerical quadrature or zero locations.

### 2.2 The explicit smoothing preserves the negative sign

For m=10^24 put delta=m^(-1/2)=10^(-12), and let M_(j,m) denote the moments of Phi_m. For j=0,1,2,3 we prove

\[
 |M_{j,m}-M_j|\le\frac9{\sqrt m}=9\cdot10^{-12}.
\]

Split the half-line at u_-=sqrt(1-delta) and u_+=sqrt(1+delta).

On [0,u_-], use 1-exp(-y)<=y for y>=0. Both extra terms in the exponential are at most 1/m: u^4/m<=1/m and exp(-sqrt(m))<=1/m. The latter follows already from exp(sqrt(m))>=m^2/24>=m. Thus the contribution to the moment difference is at most 2/m.

The middle interval has length at most 2 delta. Here u^(2j)<= (1+delta)^3<4, and both densities lie between zero and one, so its contribution is at most 8 delta.

On [u_+,infinity), the limiting density is zero and

\[
 \Phi_m(u)\le e^{-4u^2}e^{-\exp(\sqrt m)}\le m^{-1}e^{-4u^2}.
\]

For 0<=j<=3, the integral of u^(2j) exp(-4u^2) over the half-line is less than 2. To see this, bound the part [0,1] by one. For u>=1 use u^(2j)<=u^6, u^6 exp(-2u^2)<=1 (its global maximum is 27/(8e^3)<1), and exp(-2u^2)<=exp(-2u). The remaining integral is less than one-half. The upper tail contribution is therefore at most 2/m.

The sum is at most 8/sqrt(m)+4/m<=9/sqrt(m), as claimed.

For the sign transfer, the limiting M_0 is greater than one-third, since

\[
 M_0>\int_0^{1/2}(1-4u^2)\,du=\frac13.
\]

All four limiting moments are at most one. Thus the straight segment joining the two moment vectors lies inside M_0>=1/4 and 0<=M_1,M_2,M_3<=2. On this box the absolute partial derivatives of the displayed formula for c_2 are bounded, in coordinate order M_0,M_1,M_2,M_3, by

\[
 \frac2{15}+32+768,\qquad 98,\qquad 2,\qquad \frac1{60}.
\]

Their sum is 18003/20<901. The mean value estimate therefore gives

\[
 |c_{2,m}-c_2|<901\cdot9\cdot10^{-12}<10^{-8}.
\]

Combining this with c_2<-4\cdot10^(-8) proves the explicit strict bound

\[
 \boxed{\qquad c_{2,m}<-3\cdot10^{-8}.\qquad}
\]

Because c_(0,m)=M_(1,m)/(2 M_(0,m))>0,

\[
 \det\begin{pmatrix}c_{0,m}&c_{1,m}\\c_{1,m}&c_{2,m}\end{pmatrix}
 =c_{0,m}c_{2,m}-c_{1,m}^2<0.
\]

### 2.3 Concavity, all quadratic shifts, and the exact entire order

The density is manifestly positive, smooth and even. Its square-root transform has

\[
 \log V_m(v)=-4v-v^2/m-e^{m(v-1)},\qquad
 (\log V_m)''(v)=-2/m-m^2e^{m(v-1)}<0.
\]

The covariance argument in `uniform-theta-route.md`, Section 4, applies directly: with q=-V_m'/V_m strictly increasing and the same vanishing boundary terms, it gives

\[
 \frac{M_{n-1,m}M_{n+1,m}}{M_{n,m}^2}<\frac{2n+1}{2n-1}
 \quad(n\ge1).
\]

Thus gamma_n=n! M_(n,m)/(2n)! is strictly log-concave, and every shifted degree-two Jensen polynomial has distinct negative roots. This is the same uniform conclusion used for the actual arithmetic kernel.

For completeness, the transform's exact order is also controlled. It is entire by integration dominated uniformly on compact sets. If s=sqrt(|w|), then |cosh(u sqrt(w))|<=exp(su). For sufficiently large s set

\[
 U=\sqrt{1+(2/m)\log(s+e)}.
\]

On [0,U], the integral is at most U exp(sU). On u>=U, the function u exp(-m(u^2-1)) decreases for sufficiently large s, and

\[
 \frac{sU}{\exp(m(U^2-1))}=\frac{sU}{(s+e)^2}\longrightarrow0.
\]

Hence s u<=exp(m(u^2-1))/2 throughout this tail once s is large enough. Its integral is bounded above by the finite constant integral_0^infinity exp(-exp(m(u^2-1))/2) du. Consequently

\[
 \log\max_{|w|\le r}|G_m(w)|=O_m(\sqrt r\sqrt{\log(r+2)}),
\]

which proves order at most one-half. The integral on any fixed interval [b,2b], b>0, is at least a positive constant times exp(b sqrt(r)) on the positive real axis. That proves order at least one-half.

All Taylor coefficients are positive because every even moment is positive. Every property claimed in the proposition is now proved.

## 3. What the uniform proof would still need

The three-dimensional arithmetic certificate remains valid. The new counterexample proves that its extension cannot follow just from positive theta density, smoothness, rapid decay, order one-half, and strict square-root logarithmic concavity. The actual arithmetic identity must supply a stronger all-degree estimate.

A valid next step would prove L(p_d^2)>0 for every d in one logarithmic-moment family, using a property specific to the Gaussian theta coefficients. The determinant-one adjoint factor can then be extended at each step by the existing Schur formula. Choosing a factor or a continued fraction before proving these signs does not establish the arithmetic endpoint identity.
