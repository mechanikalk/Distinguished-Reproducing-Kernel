# Full off-diagonal Bergman-kernel operator investigation

Date: 2026-09-17. Scope: an independent mathematical audit of explicit operators built from the actual arithmetic-node kernel. The constructions and identities below are unconditional. None is a spectral realization of the zeros of the completed Gaussian Dedekind zeta function.

## 1. Nodes, normalized kernel, and a necessary choice of measure

Let \(B^2=\{z\in\mathbb C^2:|z|^2<1\}\), and let \(\mathcal B=A^2(B^2)\) be its Bergman space. Its reproducing kernel is

\[
 K(z,w)=c(1-z\cdot\overline w)^{-3},\qquad c>0.
\]

For each \(x\in B^2\), write \(k_x=K(\cdot,x)/\sqrt{K(x,x)}\). These vectors have norm one. Their normalized overlap is

\[
 G(x,y)=\frac{(1-|x|^2)^{3/2}(1-|y|^2)^{3/2}}
 {(1-x\cdot\overline y)^3}.
\]

In particular, \(|G(x,y)|\leq1\), and \(G(x,y)\neq0\) for every pair of interior points. Constants in the Bergman measure cancel from this normalization.

Use one representative of each nonzero Gaussian denominator class modulo units. For such a representative \(q\), define its reduced node fiber

\[
 X_q=\left\{(p_1/q,p_2/q):p_1,p_2\in\mathbb Z[i],\quad
 N(p_1)+N(p_2)<N(q),\ (p_1,p_2,q)=(1)\right\},
 \qquad m_q=|X_q|.
\]

Each \(m_q\) is finite and positive; for nonunits use \((p_1,p_2)=(1,0)\). The unit fiber is \(X_1=\{0\}\). Reduced denominator classes are unique, so these fibers partition \(X=B^2\cap\mathbb Q(i)^2\). The set \(X\) is dense in the ball.

**Unweighted obstruction.** The matrix \((G(x,y))_{x,y\in X}\) is not a bounded operator on the counting space \(\ell^2(X)\). Indeed, choose arbitrarily many distinct nodes near zero. On an \(n\)-point sufficiently small cluster, every overlap has real part at least \(1/2\); its Gram matrix has Rayleigh quotient at least \(n/2\) on the normalized constant vector. Thus its finite compression norms are unbounded. A measure or damping prescription is necessary before invoking an infinite-dimensional spectral theorem.

## 2. An explicit trace-class operator and its exact zeta trace

Define the positive finite-rank, trace-one fiber operator

\[
 B_q=\frac1{m_q}\sum_{x\in X_q}|k_x\rangle\langle k_x|.
\]

For \(\Re s>1\), set

\[
 \boxed{\ C_s=\sum_{[q]}N(q)^{-s}B_q.\ }
\]

Equivalently, \(C_s f=\sum_x w_x(s)\langle f,k_x\rangle k_x\), where \(w_x(s)=N(q_x)^{-s}/m_{q_x}\).

**Theorem 1.** The series for \(C_s\) converges in trace norm, defines a trace-norm holomorphic family in \(\Re s>1\), and satisfies

\[
 \boxed{\ \operatorname{Tr}C_s=\sum_{[q]}N(q)^{-s}
 =\zeta_{\mathbb Q(i)}(s).\ }
\]

For every real \(\sigma>1\), \(C_\sigma\) is positive, self-adjoint, trace class, and injective.

**Proof.** Since \(B_q\) is positive with trace one, \(\|B_q\|_1=1\). The majorant \(\sum_qN(q)^{-\Re s}\) converges in this half-plane. It also converges locally uniformly, as do its derivatives after inserting powers of \(\log N(q)\), by slightly decreasing the real-part bound. This proves the operator convergence and holomorphy. Continuity of the trace gives the displayed identity. The identification with the Dedekind zeta function is the denominator-to-ideal correspondence, already established in the review.

For real \(\sigma>1\),

\[
 \langle C_\sigma f,f\rangle
 =\sum_x w_x(\sigma)|\langle f,k_x\rangle|^2\geq0.
\]

If this is zero, positivity of every weight implies \(f(x)=0\) on the dense set \(X\). Continuity of the holomorphic function \(f\) implies \(f=0\). This proves injectivity. \(\square\)

This is a genuine identity using the full node space, with no zeros used in the definition of the operator. Its first trace only sees the diagonal normalization \(G(x,x)=1\). Off-diagonal geometry first appears in the higher traces.

## 3. The exact closed-cycle identity

For every positive integer \(r\),

\[
 \boxed{\ \operatorname{Tr}(C_s^r)
 =\sum_{x_1,\ldots,x_r\in X}
 \left(\prod_{j=1}^r w_{x_j}(s)\right)
 \left(\prod_{j=1}^rG(x_j,x_{j+1})\right),
 \quad x_{r+1}=x_1.\ }
\]

The series is absolutely convergent, since its absolute value is bounded termwise by the product of absolute weights, whose total is \(\zeta_{\mathbb Q(i)}(\Re s)^r\). To prove the identity, first expand finite sums of rank-one projections and take their traces; the resulting factors are exactly the displayed cyclic overlaps. Trace-norm convergence then permits the limit.

Consequently the ordinary Fredholm determinant satisfies, for \(|u|\,\|C_s\|<1\),

\[
 \log\det(I-uC_s)
 =-\sum_{r\geq1}\frac{u^r}{r}\operatorname{Tr}(C_s^r).
\]

This is the actual trace/determinant identity of this operator. The cycles contain products of geometric overlaps, and cannot be replaced by prime powers without another theorem.

## 4. A self-adjoint generator with compact resolvent

Fix a real \(\sigma>1\), and abbreviate \(C=C_\sigma\). By Theorem 1, \(C\) has positive eigenvalues \(c_j\to0\), counted with multiplicity, with \(\sum_jc_j=\zeta_{\mathbb Q(i)}(\sigma)<\infty\). Its eigenvectors form an orthonormal basis of \(\mathcal B\).

There are at least two completely explicit generators:

1. \(L_\sigma=-\log C\), with its spectral-calculus domain. It is self-adjoint, bounded below, has compact resolvent, and \(e^{-L_\sigma}=C\). Thus \(\operatorname{Tr}e^{-L_\sigma}=\zeta_{\mathbb Q(i)}(\sigma)\). This one equality does not make \(C_s\) a heat semigroup in \(s\).
2. \(A_\sigma=C^{-1}\), on \(\operatorname{Dom}A_\sigma=\operatorname{Ran}C\). It is positive self-adjoint with eigenvalues \(a_j=c_j^{-1}\to\infty\), and its inverse is trace class. Define

\[
 \boxed{\ H_\sigma=A_\sigma\oplus(-A_\sigma)
 \quad\hbox{on }\mathcal B\oplus\mathcal B.\ }
\]

Then \(H_\sigma\) is self-adjoint, has compact resolvent, and every nonreal resolvent is trace class, hence Hilbert--Schmidt. To see the last assertion, for sufficiently large \(j\), \(|z\mp a_j|^{-1}\leq2c_j\); the remaining terms are finite.

**Theorem 2 (exact spectral determinant).** The even entire function

\[
 \boxed{\ D_\sigma(z)=\det(I-z^2C^2)
 =\prod_j(1-z^2c_j^2)\ }
\]

has zeros exactly at \(\pm a_j\), with multiplicities, and away from that spectrum satisfies

\[
 \boxed{\ \frac{D_\sigma'(z)}{D_\sigma(z)}
 =-2z\operatorname{Tr}\!\left(C^2(I-z^2C^2)^{-1}\right)
 =\operatorname{Tr}(zI-H_\sigma)^{-1}.\ }
\]

**Proof.** The trace-class property of \(C^2\) proves normal convergence of the product and the usual Fredholm determinant identity. Logarithmic differentiation is locally normally convergent away from its zeros. For each eigenvalue,

\[
 \frac1{z-a_j}+\frac1{z+a_j}
 =\frac{2z}{z^2-a_j^2}
 =\frac{-2zc_j^2}{1-z^2c_j^2}.
\]

Summation proves the resolvent identity. \(\square\)

This satisfies the operator-theoretic requirements of the earlier conditional bridge more strongly than required. It gives a rigorous geometric operator and proves its own determinant identity. It does **not** identify \(D_\sigma\) with \(F(z)=\Xi_{\mathbb Q(i)}(1/2+iz)\).

This specific identity cannot be the requested zero correspondence, as an elementary local calculation already proves. The unit fiber is the origin and each of the eight norm-2 nodes has squared overlap \(1/8\) with it (see Section 6). Thus

\[
 \langle k_0,C_\sigma k_0\rangle
 \geq 1+\frac18\,2^{-\sigma}>1.
\]

Compactness and positivity imply that the largest eigenvalue \(c_{\max}\) exists and is greater than one. Hence

\[
 a_{\min}=c_{\max}^{-1}\in(0,1),\qquad D_\sigma(a_{\min})=0.
\]

In contrast, the completed zeta function from the review is strictly positive on this whole interval. Its exact theta representation is

\[
 F(z)=\frac14-\frac{z^2+1/4}{2}
 \int_0^\infty(\Theta(e^u)-1)e^{u/2}\cos(zu)\,du,
 \qquad \Theta(t)=\sum_{a,b\in\mathbb Z}e^{-\pi t(a^2+b^2)}.
\]

For \(t\geq1\), put \(v=e^{-\pi t}<1/20\); here \(\pi>3\) and \(e^3>20\) suffice. Since \(n^2\geq n\) for positive integers,

\[
 \Theta(t)\leq\left(1+\frac{2v}{1-v}\right)^2,
 \qquad
 \Theta(t)-1\leq\frac{4v}{(1-v)^2}
 \leq\frac{1600}{361}v<5e^{-\pi t}.
\]

It follows that

\[
 I:=\int_1^\infty(\Theta(t)-1)t^{-1/2}\,dt
 <\frac{5e^{-\pi}}{\pi}<\frac1{12}.
\]

For real \(|z|\leq1\), the cosine integral has absolute value at most \(I\), so

\[
 \boxed{\ F(z)\geq\frac14-\frac58 I>\frac{19}{96}>0.\ }
\]

In particular \(F(a_{\min})>0\) whereas \(D_\sigma(a_{\min})=0\). Therefore

\[
 F\neq e^aD_\sigma
\]

for every entire \(a\), even allowing an additional nonzero constant. This rules out the reciprocal-Gram candidate as the completed-zeta operator, without any zero tables, conjectures, or asymptotic zero-counting results. It does not rule out other operators with a different spectral scale.

There is also a structural density issue: \(\sum_j a_j^{-1}=\operatorname{Tr}C_\sigma<\infty\) implies \(\#\{j:a_j\leq T\}=o(T)\). To prove this, split that summable series into a finite initial segment and a tail of total less than \(\varepsilon\); the counting function divided by \(T\) is bounded by the finite-segment size divided by \(T\), plus \(\varepsilon\). The local contradiction above is already sufficient and uses none of this additional observation.

## 5. Why the denominator Hamiltonian cannot act on the actual kernel vectors

Suppose a self-adjoint operator \(T\) had every \(k_x\) in its domain and satisfied

\[
 Tk_x=\log N(q_x)\,k_x.
\]

Self-adjointness would give

\[
 (\log N(q_x)-\log N(q_y))\langle k_x,k_y\rangle=0.
\]

But the overlap is never zero, and the nodes include denominators of different norms (already 1 and 2). This is impossible.

Equivalently, a map taking an orthonormal denominator basis to these normalized geometric vectors cannot be an isometry. A change of inner product that declares the node vectors orthogonal discards the Bergman Gram form. It is a different construction and needs a separate trace theorem. This obstruction applies to the stated assignment of eigenvectors; it does not exclude a self-adjoint operator with more complicated node-space eigenfunctions.

## 6. The parameter family is not a heat semigroup

The sole denominator class of norm 2 is represented by \(q=1+i\). Its fiber consists of eight nodes:

\[
 (u/q,0),\ (0,u/q),\qquad u\in\{1,-1,i,-i\}.
\]

The zero numerator is not reduced for this denominator. Each of the eight nodes has \(|x|^2=1/2\), so

\[
 |G(0,x)|^2=(1-|x|^2)^3=1/8,
 \qquad \operatorname{Tr}(B_1B_{1+i})=1/8.
\]

There is no Gaussian denominator norm 3; the next norm is 4. In trace norm, as real \(\sigma\to\infty\),

\[
 C_\sigma=B_1+2^{-\sigma}B_{1+i}+O(4^{-\sigma}).
\]

The remainder estimate follows by fixing \(\sigma_0>1\) and bounding \(\sum_{N(q)\geq4}N(q)^{-\sigma}\) by a constant times \(4^{-\sigma}\). Expanding the square yields

\[
 \operatorname{Tr}(C_\sigma^2)
 =1+\frac14\,2^{-\sigma}+O(4^{-\sigma}),
\]

whereas

\[
 \operatorname{Tr}C_{2\sigma}
 =\zeta_{\mathbb Q(i)}(2\sigma)=1+O(4^{-\sigma}).
\]

Thus \(C_\sigma^2\neq C_{2\sigma}\) for all sufficiently large \(\sigma\). No fixed self-adjoint \(T\) can satisfy \(C_\sigma=e^{-\sigma T}\) throughout this parameter range. The equality of the first traces does not constitute a heat-trace realization with one generator.

## 7. Exact second-coefficient obstruction for a prime-kernel Euler determinant

A natural attempted repair is to keep only prime denominator fibers:

\[
 C_s^{\rm prime}=\sum_{[\pi]\ {
m prime}}N(\pi)^{-s}B_\pi.
\]

Its first trace is correctly the Gaussian prime series \(P_K(s)=\sum_\pi N(\pi)^{-s}\). If its determinant reproduced the prime Euler generating product,

\[
 \det(I-uC_s^{\rm prime})\stackrel{?}{=}
 \prod_\pi(1-uN(\pi)^{-s}),
\]

then equality of the \(u^2\) coefficients of the logarithms would require

\[
 \operatorname{Tr}\left((C_s^{\rm prime})^2\right)
 =\sum_\pi N(\pi)^{-2s}.
\]

This requirement fails exactly, not just numerically. In the eight-node norm-2 fiber, for each fixed node the other overlaps squared are:

- self: \(1\);
- opposite point on the same coordinate axis: \(1/729\);
- the two quarter-turn points on that axis: \(1/125\) each;
- the four points on the other coordinate axis: \(1/64\) each.

These values follow immediately by substituting inner products \(1/2,-1/2,\pm i/2,0\) in the normalized kernel. Consequently

\[
 b_2:=\operatorname{Tr}(B_{1+i}^2)
 =\frac18\left(1+\frac1{729}+\frac2{125}+\frac1{16}\right)
 =\frac{1574453}{11664000}
 \approx0.13498396776406035.
\]

The next Gaussian prime norm is 5, giving in trace norm

\[
 C_\sigma^{\rm prime}=2^{-\sigma}B_{1+i}+O(5^{-\sigma}).
\]

Therefore

\[
 \operatorname{Tr}\left((C_\sigma^{\rm prime})^2\right)
 =b_2\,4^{-\sigma}+O(10^{-\sigma}),
\]

while the required Euler coefficient is

\[
 \sum_\pi N(\pi)^{-2\sigma}=4^{-\sigma}+O(25^{-\sigma}).
\]

Since \(b_2\neq1\), the generating determinant identity is impossible on the convergence half-plane.

Even setting \(u=1\) alone does not evade this obstruction. For large \(\sigma\), the operator norm and trace norm of \(C_\sigma^{\rm prime}\) are \(O(2^{-\sigma})\). Its determinant logarithm and the Euler logarithm have the same first term \(-P_K(\sigma)\), but their difference is

\[
 \log\det(I-C_\sigma^{\rm prime})
 -\log\prod_\pi(1-N(\pi)^{-\sigma})
 =\frac{1-b_2}{2}\,4^{-\sigma}+O(8^{-\sigma}).
\]

Here all terms of degree at least three are \(O(8^{-\sigma})\), and the second-trace remainders are smaller. Thus the univariate determinant also fails.

## 8. Established result and remaining obligation

The full off-diagonal kernel yields an explicitly defined, injective positive trace-class operator, an exact zeta first-trace identity, exact convergent closed-cycle formulas, and a signed self-adjoint operator with a fully proved spectral determinant identity. These are constructive results.

The same computation establishes concrete obstructions: the raw Gram matrix is unbounded on the counting space; denominator energies cannot be assigned to its nonorthogonal kernel vectors; the zeta-trace family is not a semigroup; prime-fiber determinants have the wrong second trace coefficient; and the reciprocal-Gram generator has too sparse a spectrum to encode the completed zeta zeros.

The unresolved part is an independently derived operator with the correct spectral density and an arithmetic-to-resolvent trace formula for the completed function. It is not justified to rename any of the identities above as that missing formula. No proof of RH, of the Gaussian GRH target, or of a broader generalized zeta critical-line theorem follows.
