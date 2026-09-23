# An explicit moment map into the enriched state space

Date: 2026-09-17. This note specifies an exact operator-identification target, constructs its first three feature vectors, and proves what an all-index extension would imply. It does not establish the unproved extension.

Write

\[
G(w)=\sum_{n\ge0}a_nw^n,\qquad
R(w)=\frac{G'(w)}{G(w)}=\sum_{n\ge0}(-1)^nc_nw^n.
\]

The coefficients are defined from the actual Gaussian theta integrals, with no zero locations used. They obey

\[
c_0=a_1/a_0,\qquad
(-1)^nc_n=\frac{(n+1)a_{n+1}-\sum_{k=1}^na_k(-1)^{n-k}c_{n-k}}{a_0}.
\]

## 1. The precise geometric identity to seek

Choose the positive Hilbert structure on the enriched space \(\Sigma'\), for example the Bergman space of the ball with its normalized volume measure. Seek explicit vectors \(v_0,v_1,\ldots\), defined from the arithmetic data, satisfying

\[
\boxed{\ \langle v_i,v_j\rangle=c_{i+j}\quad(i,j\ge0).\ }
\tag{1}
\]

This is an identity between the geometric Gram form and the logarithmic arithmetic coefficients. It proves every unshifted Hankel positivity inequality at once:

\[
\sum_{i,j=0}^d\overline{p_i}p_jc_{i+j}
=\left\|\sum_{j=0}^dp_jv_j\right\|^2\ge0.
\]

The existing Bergman reproducing identity does not yet imply (1). Any vectors placed in a positive Bergman space have a positive Gram matrix; their particular Gram entries must still be shown to equal these particular \(c_n\). Declaring that equality to be the inner product before proving its positivity would assume the desired result.

## 2. Three feature vectors are already constructed

For normalized ball volume, the functions

\[
e_0(z)=1,\qquad e_1(z)=\sqrt3\,z_1,\qquad
e_2(z)=\sqrt3\,z_2
\]

are orthonormal Bergman features. Put

\[
h_0=c_0,\quad h_1=c_2-c_1^2/c_0,\quad
b=c_3-c_1c_2/c_0,\quad
h_2=c_4-c_2^2/c_0-b^2/h_1.
\]

All three numbers \(h_j\) have already been certified strictly positive by exact theta-integral bounds in `results/adjoint-factor-certificate.json`. Thus the vectors

\[
\begin{aligned}
v_0&=\sqrt{h_0}\,e_0,\\
v_1&=\frac{c_1}{\sqrt{h_0}}e_0+\sqrt{h_1}\,e_1,\\
v_2&=\frac{c_2}{\sqrt{h_0}}e_0+
      \frac{b}{\sqrt{h_1}}e_1+\sqrt{h_2}\,e_2
\end{aligned}
\tag{2}
\]

are genuine explicitly defined vectors satisfying (1) for \(0\le i,j\le2\). Their triangular synthesis factor \(Q\), whose columns are their feature coordinates, obeys

\[
Q^*Q=B_3^{(0)},\qquad
S=Q\operatorname{diag}(h_0,h_1,h_2)^{-1/2},\qquad
\det S=1.
\]

Thus the normalized enriched vectors have precisely the determinant-one Gram matrix already constructed in the paper. This embedding into the Bergman space is mathematically valid, but its choice of orthonormal coordinates is arbitrary; it does not establish a special relation to the original rational-node vectors.

The next extension makes the obstacle concrete. Set \(B=B_3^{(0)}\) and \(b_3=(c_3,c_4,c_5)^\mathsf T\). A vector \(v_3\) with the required inner products has projection onto the existing span prescribed by \(B^{-1}b_3\). Its remaining squared norm must equal

\[
\boxed{\ h_3=c_6-b_3^\mathsf T B^{-1}b_3.\ }
\tag{3}
\]

If \(h_3\ge0\), choose a new orthonormal feature \(e_3\), add \(\sqrt{h_3}e_3\), and obtain the next vector. If \(h_3<0\), no positive Hilbert-space extension exists. This is why the off-diagonal correlations affect extension even when the original pointwise reproducing identity is fixed. A proof valid for every step is the remaining requirement.

The shifted construction is identical with \(c_n\) replaced by \(c_{n+1}\); its first three vectors are also certified. A finite Gram construction specifies only a finite piece of the shift relation and cannot by itself identify a unique infinite operator.

## 3. An all-index Gram identity gives a bounded self-adjoint shift

Assume (1) has been proved. On the algebraic span define the candidate shift by

\[
Tv_n=v_{n+1}.
\tag{4}
\]

The Hankel identity gives formal symmetry because \(c_{i+j+1}\) is unchanged when the shift is moved from one index to the other. Boundedness and well-definedness follow from analyticity, rather than an additional operator hypothesis.

Choose any \(r>0\) for which \(R\) is analytic on a neighborhood of the closed radius-\(r\) disk. Cauchy's estimate gives \(|c_n|\le C_r r^{-n}\). For a finite coefficient vector \(p\), put

\[
q_k=\left\|\sum_jp_jv_{j+k}\right\|^2.
\]

Then \(q_k\le C_p r^{-2k}\). Hankel symmetry and Cauchy--Schwarz give \(q_k^2\le q_0q_{2k}\). Iteration yields

\[
q_1\le q_0^{1-2^{-m}}q_{2^m}^{2^{-m}}
\le q_0^{1-2^{-m}}C_p^{2^{-m}}r^{-2}.
\]

Letting \(m\to\infty\) proves \(q_1\le r^{-2}q_0\); if \(q_0=0\), the first Cauchy--Schwarz inequality already proves \(q_1=0\). Hence (4) is well-defined on linear relations and extends to a bounded self-adjoint operator on the closed feature span, with \(\|T\|\le1/r\).

Its Neumann series proves the exact local identity

\[
\boxed{\ R(w)=\langle v_0,(I+wT)^{-1}v_0\rangle.\ }
\tag{5}
\]

If the shifted Gram family is also positive, then \(T\ge0\), since \(\langle\sum p_iv_i,T\sum p_jv_j\rangle=\sum\overline p_ip_jc_{i+j+1}\ge0\). The paper proves that the unshifted family alone already implies the required zero theorem by analytic continuation of (5), followed by positivity of \(G\) on the nonnegative real axis. It is not necessary to assume both families in order to finish the theorem.

## 4. Scalar resolvents and trace resolvents must be distinguished

Equation (5) is a scalar matrix element of a resolvent. It is not automatically the operator trace. Under positivity and the subsequent zero theorem, write the distinct negative zeros of \(G\) as \(-1/t\), with positive integer multiplicity \(m_t\). The genus-zero product gives

\[
R(w)=\sum_t\frac{m_tt}{1+wt},\qquad
c_n=\sum_tm_tt^{n+1},\qquad
\sum_tm_tt=c_0<\infty.
\tag{6}
\]

The cyclic moment operator in (5) has one eigenvector per distinct atom \(t\), with squared component of \(v_0\) equal to \(m_tt\). An operator trace instead needs an eigenspace of dimension \(m_t\). Construct \(T_{\rm mult}\) with eigenvalue \(t\) repeated \(m_t\) times, and set

\[
H=-T_{\rm mult}^{-1}
\]

on its maximal diagonal domain. It is self-adjoint; its nonreal resolvents are trace class because \(\sum_tm_tt<\infty\). Now (6) gives

\[
\boxed{\ R(w)=\operatorname{Tr}(wI-H)^{-1}.\ }
\tag{7}
\]

This reconstruction occurs after the zero theorem. Treating it as an independent proof of that theorem would be circular. The resolvent trace here concerns the squared spectral variable \(w\) of \(G\); the signed square-root operator for \(F\) has a different trace regularization requirement.

## 5. A direct trace-power alternative

An independently constructed positive trace-class operator \(T\), with an arithmetic proof of

\[
\boxed{\ \operatorname{Tr}T^{n+1}=c_n\quad(n\ge0),\ }
\tag{8}
\]

would bypass the multiplicity reconstruction. Near zero,

\[
\frac{d}{dw}\log\det(I+wT)
=\sum_{n\ge0}(-w)^n\operatorname{Tr}T^{n+1}=R(w).
\]

Both normalized functions equal one at zero, so

\[
\det(I+wT)=G(w)/G(0)
\]

locally and then everywhere by the identity theorem. Taking \(H=-T^{-1}\) on the orthogonal complement of its kernel gives (7). In the positive Hilbert space of Hilbert--Schmidt operators, the vectors \(v_n=T^{n+1/2}\) also satisfy (1).

For a weighted node projection operator, (8) is a family of explicit closed-cycle identities involving off-diagonal Bergman overlaps. Its first trace alone is insufficient. Existing computations show that the simplest weighted node operators have incorrect higher traces, so a new arithmetic construction or an additional identity is required.

The two concrete targets are therefore (1), a full geometric moment-map identity, or (8), a full trace-power identity for an independently defined positive operator. Both explain precisely how adjointness would deliver the desired inequality once the arithmetic identification is established.
