# Heat deformation: an unconditional all-size region and the exact missing propagation

Date: 2026-09-17. This investigation establishes all-size logarithmic-moment positivity for a specified positive heat deformation of the Gaussian theta kernel. It does **not** establish that positivity at deformation parameter zero.

## 1. Definitions and scaling

Using the manuscript's normalization, define, for every real `t`,

\[
\Phi_t(u)=e^{tu^2}\Phi(u),\qquad
F_t(z)=\int_0^\infty\Phi_t(u)\cos(zu)\,du,\qquad
G_t(w)=\int_0^\infty\Phi_t(u)\cosh(u\sqrt w)\,du.
\]

Thus `F_t(z)=G_t(-z^2)` and `F_0(z)=Xi_K(1/2+iz)`. The square root is notation for the entire cosh power series. The proven bound `Phi(u) <= C exp(5u/2-pi exp(u))` ensures locally uniform convergence with all derivatives, including derivatives in `t`. For each fixed `t`, `F_t` has order at most one and `G_t` has order at most one-half. Indeed `|t|u^2+5u/2 <= (pi/2)e^u+C_t`, and the same gamma-integral estimate as in the manuscript applies to the remaining exponential tail. All coefficients of `G_t` are strictly positive.

De Bruijn's strip theorem, with the explicit normalization stated as Theorem 1 on page 246 of [Newman's original 1976 paper](https://sites.math.northwestern.edu/~auffing/papers/Newman.pdf), is: if the Fourier transform of a real even function with sufficiently fast decay has zeros in `|Im z| <= Delta`, multiplying that function by `exp(delta u^2)` places the new zeros in

\[
|\operatorname{Im}z|\le\sqrt{\max(\Delta^2-2\delta,0)}.
\]

The hypotheses concern a bound `O(exp(-|u|^gamma))` for some `gamma>2`, which the theta bound satisfies. The factor one-half between full Fourier and cosine transforms does not change zeros. The original Gaussian completion has zeros in `|Im z| <= 1/2`, by the Euler product, functional equation, and cancellation of trivial zeros in the completion. Therefore the parameter in our normalization is **1/8**, not 1/2.

The exact source pages were downloaded as `tmp/newman-1976.pdf`, rendered as `tmp/newman-theorems-3.png` and `tmp/newman-theorems-4.png`, and visually checked. Page 246 states the factor `2 delta` and also explicitly gives `-1/8` in Newman's opposite sign convention `exp(-b u^2)`. Original attribution: N. G. de Bruijn, *The roots of trigonometric integrals*, Duke Math. J. 17 (1950), 197–226, Theorem 13.

The original paper is now preserved as `sources/de-bruijn-1950-trigonometric-integrals.pdf` from the [Delft repository](https://repository.tudelft.nl/file/File_524a4d3c-0858-4c55-b425-8c8ce1fb89da). The root agent independently inspected printed pages 204–205: Theorem 13 uses multiplier `exp(lambda^2 u^2/2)` and resulting squared strip half-width `max(Delta^2-lambda^2,0)`, giving the identical `t=lambda^2/2` normalization. The manuscript cites this original source directly.

## 2. A proved all-dimension result

**Theorem.** For every `t>=1/8`, every zero of `G_t` is negative real. Write

\[
R_t(w)=G_t'(w)/G_t(w)=\sum_{n\ge0}(-1)^nc_n(t)w^n,
\qquad B_d^{(\epsilon)}(t)=(c_{i+j+\epsilon}(t))_{i,j<d}.
\]

Then both `B_d^(0)(t)` and `B_d^(1)(t)` are positive definite for **every** positive integer `d`. Consequently the nested LDL construction in the paper gives determinant-one adjoint factors of both normalized families for every dimension in this parameter range.

**Proof.** Apply strip contraction with `Delta=1/2` and `delta=t`. For `t>=1/8` the resulting strip has width zero. Since `F_t(0)>0`, its real zeros are nonzero, so the zeros of `G_t` are negative. Its order is below one, hence

\[
G_t(w)=a_0(t)\prod_j(1+\alpha_j(t)w),\quad
\alpha_j(t)>0,\quad\sum_j\alpha_j(t)<\infty.
\]

Logarithmic differentiation gives `c_n(t)=sum_j alpha_j(t)^(n+1)`. Thus for a nonzero real polynomial `p`, the two quadratic forms are

\[
\sum_j\alpha_j(t)p(\alpha_j(t))^2,\qquad
\sum_j\alpha_j(t)^2p(\alpha_j(t))^2.
\]

Both are strictly positive: `G_t` is nonpolynomial because every coefficient is positive, and an entire function of order less than one with finitely many zeros is a polynomial. Its infinitely many zeros give infinitely many distinct reciprocal nodes, including multiplicities in the sums. A polynomial cannot vanish at all of them. This proves all-size positivity. The existing compatible pivot normalization then supplies the factors. □

This starting theorem uses an existing global zero-location theorem for the **deformed** function. It is not a new Hilbert–Pólya proof, and its factors do not identify `F_0` with a self-adjoint determinant.

## 3. Exact arithmetic evolution, without knowing zeros

Let `M_n(t)=integral Phi(u) exp(tu^2) u^(2n) du` and `a_n(t)=M_n(t)/(2n)!`. Direct differentiation gives

\[
\dot M_n=M_{n+1},\quad
\dot a_n=2(n+1)(2n+1)a_{n+1},\quad
\partial_tF_t=-\partial_z^2F_t,\quad
\partial_tG_t=4wG_t''+2G_t'.
\]

Near `w=0`, where `G_t` is nonzero, these imply the Riccati evolution

\[
\partial_tR_t=4wR_t''+6R_t'+4R_t^2+8wR_tR_t'.
\]

Comparison of coefficients yields the explicit infinite system

\[
\boxed{\ \dot c_n=-2(n+1)(2n+3)c_{n+1}
+4(n+1)\sum_{k=0}^{n}c_kc_{n-k}.\ }
\]

To check the convolution factor, the coefficients from `4R^2` contribute `4 sum`, while those from `8wRR'` contribute `8 sum k c_k c_(n-k)=4n sum`. In particular,

\[
\dot c_0=-6c_1+4c_0^2,\qquad
\dot c_1=-20c_2+16c_0c_1.
\]

These identities derive from the arithmetic integral and hold for every real `t`; they make no positivity assumption.

## 4. A sufficient backward propagation bound

Set `T=1/8` and choose either one of the Hankel families. Suppose that, for each `d`, one can prove an integrable real bound `m_d(t)` on `[0,T]` with

\[
\boxed{\ \dot B_d(t)\preceq m_d(t)B_d(t)\quad(0\le t\le T).\ }
\]

Then

\[
B_d(t)\succeq
\exp\!\left(-\int_t^T m_d(s)\,ds\right)B_d(T)>0.
\]

Indeed, put `q(t)=integral_0^t m_d(s) ds`. The derivative of `exp(-q(t))B_d(t)` is negative semidefinite. Integrating in the Loewner order from `t` to `T` proves the displayed estimate. No eigenvalue or pivot can reach zero. At `t=0` this gives the required all-size condition and therefore the Gaussian critical-line theorem by the paper's established one-family criterion.

The scalar `m_d` may depend on dimension. An independent bound valid on the whole interval is essential. Defining it using `B_d^(-1/2)` already assumes positive definiteness and cannot supply the proof. Neither the entrywise evolution above nor the quadratic inequalities below presently proves this matrix inequality. A determinant-one normalization cannot be introduced through a zero determinant to avoid this issue.

Equivalently, it would suffice to establish `det B_d(t) != 0` for every `d` and every `t` in `[0,1/8]`: the endpoint is positive definite and inertia is constant on a continuous nonsingular Hermitian path. The normalized determinant-one path is then available, but normalizing before proving nonvanishing is circular.

## 5. A rigorous limitation of the quadratic route

For `V_t(v)=Phi_t(sqrt(v))`,

\[
\log V_t(v)=tv+\log V_0(v),\qquad
(\log V_t)''=(\log V_0)''<0.
\]

Therefore the manuscript's covariance proof applies to **every real heat parameter** and proves every shifted degree-two Jensen inequality there. All moments and integration-by-parts boundary terms remain valid because the tail remains superexponential. The quadratic adjoint factors thus continue through every real `t`.

Nevertheless, there exists a negative `t` for which `F_t` has nonreal zeros. This follows from Newman's Theorem 2 (pp. 246–247): a finite positive even density whose Gaussian dampings all have real Fourier zeros must either be atomic or obey a lower bound `K u^(2m) exp(-A u^4-B u^2)`. The theta density is positive and continuous, so is not atomic, and its superexponential upper bound contradicts any such lower bound as `u` tends to infinity. Thus not all negative parameters can satisfy all-size positivity. The strict square-root concavity and all quadratic factors alone cannot distinguish this failure.

More precisely there is a finite real threshold `Lambda_K<=1/8` such that all zeros of `F_t` are real exactly for `t>=Lambda_K`. Upward closure is de Bruijn's theorem applied to a real-zero parameter. Closedness follows from local uniform convergence of `F_t` and Hurwitz's theorem; `F_t(0)>0` excludes an identically zero limit. Finiteness below follows from the preceding Newman consequence. The actual target is the unproved inequality `Lambda_K<=0`.

## 6. Status

Established here: every normalized adjoint factor exists in every dimension for `t>=1/8`; exact arithmetic evolution; all quadratic shifts for all real `t`; a precise sufficient backward matrix estimate; and an obstruction to deducing the latter from square-root concavity alone. Unproved: backward positivity from `1/8` to zero. This gap is the original critical-line problem, not a removable normalization detail.

## 7. A further unconditional positive-axis inequality

There is one useful strengthening of the quadratic result that does not require any heat propagation. For every real `t`, every integer `n>=0`, and every real `x>=0`,

\[
\boxed{\ (G_t^{(n+1)}(x))^2-G_t^{(n)}(x)G_t^{(n+2)}(x)>0.\ }
\]

**Proof.** Fix `t,n` and put `gamma_j=G_t^(j)(0)`. The proven moment inequality says `gamma_j^2>gamma_(j-1)gamma_(j+1)`, so `q_k=gamma_(n+k+1)/gamma_(n+k)` is strictly decreasing in `k`. For `x>0`, let `H(x)=G_t^(n)(x)` and give each nonnegative integer `k` probability

\[
p_k=\frac{\gamma_{n+k}x^k}{k!H(x)}.
\]

All these probabilities are positive. Directly differentiating the positive series gives

\[
\mathbb E q_k=H'/H,\qquad
\mathbb E k=xH'/H,\qquad
\mathbb E(kq_k)=xH''/H.
\]

Because `k` increases and `q_k` strictly decreases, their covariance is strictly negative. This can be seen by summing `(j-k)(q_j-q_k)p_jp_k<0` over unequal pairs. Therefore `x(H''/H-(H'/H)^2)<0`, proving the claim for `x>0`. At `x=0` it is exactly the already proved strict quadratic inequality. All expectations are finite since `H` is entire, and `q_k` is bounded above by `q_0`. □

In particular `-R_t'(x)>0` on the nonnegative real axis. For the original parameter this proves the positive diagonal of the shifted logarithmic kernel in `notes/adjoint-kernel-route.md`. It does not prove that kernel is positive on arbitrary finite point sets. The same distribution obeys `Var(k)<E(k)` for `x>0`, by the usual derivative identity `Var(k)=x d(E(k))/dx`. These claims concern the positive `w` axis; the Fourier zero problem corresponds to negative `w` and cannot be resolved by substituting an unjustified sign change.
