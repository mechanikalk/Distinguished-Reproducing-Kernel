# From the enriched state space to the completed-zeta determinant

This note isolates a sufficient, noncircular operator identity. The functional-analytic implications below are proved. The arithmetic matching condition is an outstanding obligation, not an established identity.

Write the entire function already constructed from the Gaussian theta kernel as

\[
G(w)=\sum_{n\ge0}a_nw^n,\qquad a_0>0,\qquad
\frac{G'(w)}{G(w)}=\sum_{n\ge0}(-1)^nc_nw^n
\]

near zero. These coefficients are computed from theta integrals, independently of any assertion about the zeros.

## 1. Retaining the full enriched space

Suppose positive reproducing kernels satisfy \(K_{s+t}(x,y)=K_s(x,y)K_t(x,y)\). On the corresponding Hilbert tensor product, diagonal restriction extends to a coisometry

\[
M:\mathcal H_s\widehat\otimes\mathcal H_t\longrightarrow\mathcal H_{s+t},
\qquad \Delta=M^*,\qquad M\Delta=I.
\]

Indeed \(\Delta k_x^{s+t}=k_x^s\otimes k_x^t\) preserves inner products of kernel sections, whose span is dense. Consequently

\[
Q=I-\Delta M
\]

is the orthogonal projection onto \(\ker M\), and

\[
\mathcal A\Psi=(M\Psi,Q\Psi):
\mathcal H_s\widehat\otimes\mathcal H_t
\longrightarrow
\Sigma':=\mathcal H_{s+t}\oplus\ker M
\]

is unitary, with inverse \(\mathcal A^*(f,r)=\Delta f+r\). Thus all of the original tensor state is retained. In the stated compact weight example, the decomposition is \(18=10+8\); no dimension is discarded.

This finite example is one compact packet. For the nonpolynomial function \(G\), the complete arithmetic carrier must contain infinitely many states, for example the Hilbert direct sum of complete packets indexed by Gaussian denominator classes:

\[
\mathcal E_\infty=\widehat\bigoplus_{[q]}\mathcal E_q,
\qquad
\Sigma'_\infty=\widehat\bigoplus_{[q]}
  \bigl(\mathcal H_{3,q}\oplus\ker M_q\bigr),
\qquad \mathcal A_\infty=\bigoplus_{[q]}\mathcal A_q.
\]

Each \(\mathcal A_q\) retains all eighteen packet coordinates, and their direct sum is unitary. After an orientation/phase convention, each finite packet matrix can have determinant exactly one, as can every complete finite packet cutoff. This does not define an ordinary determinant for the infinite unitary; that requires additional hypotheses. In the sections below, \(\Sigma'\) denotes the complete arithmetic carrier, such as \(\Sigma'_\infty\), rather than a single eighteen-dimensional packet. This is an assembly of intact enriched packets, not an objection based on dimension loss.

This proves reconstruction and adjointness. A further operator on this complete space must specify the arithmetic dynamics. The unitary change of state coordinates alone preserves every spectrum and trace; it does not determine the desired trace values. The construction below uses the entire \(\Sigma'\), including its remainder summand.

## 2. An explicit feature construction

Let \((X,\mu)\) be a measure space and \(\psi:X\to\Sigma'\) a strongly measurable feature map, independently defined from the arithmetic nodes, such that

\[
\int_X\|\psi(x)\|^2\,d\mu(x)<\infty.
\]

Use inner products linear in the second argument. Define

\[
(Jf)(x)=\langle\psi(x),f\rangle,
\qquad J:\Sigma'\to L^2(X,\mu),
\qquad T=J^*J.
\]

Then \(J\) is Hilbert--Schmidt and \(T\) is positive trace class, with

\[
\operatorname{Tr}T=\|J\|_{\mathrm{HS}}^2
=\int_X\|\psi(x)\|^2\,d\mu(x).
\]

Put \(k(x,y)=\langle\psi(x),\psi(y)\rangle\). The integral kernel of \(JJ^*\) is \(k\), and for every integer \(m\ge1\),

\[
\boxed{\quad
\operatorname{Tr}(T^m)
=\int_{X^m}k(x_1,x_2)k(x_2,x_3)\cdots k(x_m,x_1)
\,d\mu(x_1)\cdots d\mu(x_m).
\quad} \tag{1}
\]

For \(m=1\), this means the diagonal integral above. Every integral is absolutely convergent: Cauchy--Schwarz bounds the absolute value of the cyclic product by \(\prod_{j=1}^m\|\psi(x_j)\|^2\). Expand the trace first for simple finite-dimensional feature maps. Approximate \(\psi\) in \(L^2(X;\Sigma')\) by those maps; the associated \(J\)'s converge in Hilbert--Schmidt norm, the \(T\)'s in trace norm, and the cyclic integrals converge by the same multilinear bound. This proves (1).

Complex conjugation is essential. In particular,

\[
\operatorname{Tr}(T^2)=\int_{X^2}|k(x,y)|^2\,d\mu(x)d\mu(y),
\]

because \(k(y,x)=\overline{k(x,y)}\). Enriched features \(\psi(x)=(u(x),v(x))\) give
\(k(x,y)=\langle u(x),u(y)\rangle+\langle v(x),v(y)\rangle\); the second summand and all cross terms in cyclic products are retained.

## 3. The exact arithmetic condition that suffices

**Trace-moment bridge theorem.** For the feature operator above, suppose the same independently specified \(T\) satisfies

\[
\boxed{\qquad \operatorname{Tr}(T^m)=c_{m-1}
\quad\text{for every }m\ge1.\qquad} \tag{2}
\]

Then

\[
\boxed{\qquad \det(I+wT)=\frac{G(w)}{a_0}\qquad(w\in\mathbb C).\qquad} \tag{3}
\]

In particular all zeros of \(G\) are negative real.

**Proof.** Write the nonzero eigenvalues of the positive trace-class operator as \(t_j>0\), with their integer multiplicities. The Fredholm product \(D(w)=\prod_j(1+wt_j)\) converges locally uniformly and defines an entire function with \(D(0)=1\). For \(|w|\|T\|<1\), absolute convergence gives

\[
\frac{D'(w)}{D(w)}
=\operatorname{Tr}\bigl(T(I+wT)^{-1}\bigr)
=\sum_{n\ge0}(-1)^nw^n\operatorname{Tr}(T^{n+1})
=\frac{G'(w)}{G(w)}.
\]

Therefore \(D=G/a_0\) near zero. The identity theorem extends the equality to the entire plane. The zeros of the product are precisely \(-1/t_j\), with multiplicity. No reality-of-zeros assertion entered the construction. \(\square\)

The word **trace** in (2) matters: a scalar moment realization \(c_n=\langle\xi,B^n\xi\rangle\) allows arbitrary spectral masses and is not itself the operator trace identity. Constructing its inner product from the very Hankel matrices whose positivity is unproved would also assume the needed positivity.

## 4. The self-adjoint operator and its domain

Discard only the null space of \(T\), which contributes no determinant factors, and set \(\mathcal H_0=(\ker T)^\perp\). On this space define

\[
H=-T^{-1},\qquad
\operatorname{Dom}H=\operatorname{Ran}(T|_{\mathcal H_0}).
\]

In its orthonormal eigenbasis,

\[
H e_j=-t_j^{-1}e_j,
\qquad
\operatorname{Dom}H=
\left\{\sum_jf_je_j:\sum_j\frac{|f_j|^2}{t_j^2}<\infty\right\}.
\]

This domain is dense, \(H\) is self-adjoint, and its resolvent is compact. For every \(w\) outside its spectrum,

\[
(wI-H)^{-1}=T(I+wT)^{-1}\big|_{\mathcal H_0}
\]

is trace class. Consequently (2) proves the desired identity, with no missing additive constant,

\[
\boxed{\quad \frac{G'(w)}{G(w)}=
\operatorname{Tr}(wI-H)^{-1}.\quad} \tag{4}
\]

The normalization \(D(0)=1=G(0)/a_0\) fixes the multiplicative constant in (3). For \(\operatorname{Im}w\ne0\), the adjoint resolvent identity now yields

\[
-\frac{\operatorname{Im}\bigl(G'(w)\overline{G(w)}\bigr)}{
\operatorname{Im}w}
=|G(w)|^2\bigl\|(wI-H)^{-1}\bigr\|_{\mathrm{HS}}^2\ge0.
\]

Thus this inequality is a consequence of the arithmetic trace identification, once positivity comes from an independently constructed adjoint product.

## 5. An equivalent route through Gram determinants

For the same feature map, the exterior-power trace formula gives

\[
\operatorname{Tr}(\wedge^mT)
=\frac1{m!}\int_{X^m}
\det\bigl[k(x_i,x_j)\bigr]_{i,j=1}^m\,d\mu^m. \tag{5}
\]

This follows by integrating the squared norm of
\(\psi(x_1)\wedge\cdots\wedge\psi(x_m)\); its squared norm is exactly the Gram determinant. Finite-dimensional approximation proves the general formula, and Hadamard's bound controls the integral. The determinant coefficients are \(D(w)=\sum_mw^m\operatorname{Tr}(\wedge^mT)\). Hence a second, equivalent sufficient arithmetic identity is

\[
\boxed{\quad
\frac1{m!}\int_{X^m}\det[k(x_i,x_j)]\,d\mu^m
=\frac{a_m}{a_0}
=\frac1{a_0(2m)!}\int_0^\infty\Phi(u)u^{2m}\,du
\quad(m\ge1).\quad} \tag{6}
\]

Equations (2) and (6) are equivalent by the Newton identities. Formula (6) compares the original theta coefficients directly to volumes of enriched states. Normalizing a Gram matrix by a congruence \(B\mapsto E^*BE\) multiplies its determinant by \(|\det E|^2\); that factor must be retained in (5)--(6). Setting the normalized determinant to one does not remove the original volume factor. The spectral determinant in (3) equals one at zero and varies with \(w\).

## 6. Concrete next construction and first checks

Specify the node measure and the feature map into the **full** \(\Sigma'\), including the retained remainder, before using the target moments to verify it. One may also use finite full tensor packets and prove that their positive operators converge in trace norm to one \(T\). For fixed \(m\), trace-norm convergence with bounded norms then implies convergence of \(\operatorname{Tr}(T_N^m)\); a different fitted operator for each \(m\) does not establish (2).

The first three exact identities to test are, with \(e_j=a_j/a_0\),

\[
\begin{aligned}
\int\|\psi(x)\|^2\,d\mu &= c_0=e_1,\\
\iint|k(x,y)|^2\,d\mu^2 &= c_1=e_1^2-2e_2,\\
\iiint k(x,y)k(y,z)k(z,x)\,d\mu^3
&=c_2=e_1^3-3e_1e_2+3e_3.
\end{aligned}
\]

They distinguish a reconstruction identity from the required zeta identity. Relative to \(\Sigma'=\mathcal H_{s+t}\oplus\ker M\), a positive candidate has block form
\(T=\begin{psmallmatrix}B&C\\C^*&D\end{psmallmatrix}\), and

\[
\operatorname{Tr}T=\operatorname{Tr}B+\operatorname{Tr}D,
\qquad
\operatorname{Tr}(T^2)=\operatorname{Tr}(B^2)+\operatorname{Tr}(D^2)
+2\|C\|_{\mathrm{HS}}^2.
\]

This is the first place where coupling to the richer state enters the determinant's coefficients. The reconstruction map determines the two state summands. Establishing (2) or (6) still requires a formula for their arithmetic dynamics and couplings, valid at every order.

The previously constructed denominator-weighted node operator already satisfies its own cyclic integral identity, but its known first trace is \(\zeta_{\mathbb Q(i)}(\sigma)\), not automatically \(c_0\). Even after rescaling its first trace to \(c_0\), all higher equalities in (2) remain separate arithmetic obligations. No such all-order matching identity is proved in this note.
