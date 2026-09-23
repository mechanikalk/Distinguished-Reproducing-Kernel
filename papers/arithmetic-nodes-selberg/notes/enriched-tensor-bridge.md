# Retaining the tensor remainder: a unitary enriched-state decomposition

Date: 2026-09-17. This note proves the user's enriched tensor construction under the exact reproducing-kernel product identity. The remainder is retained throughout; no dimension reduction is imposed.

## 1. Product kernels give a coisometric multiplication map

Let \(\mathcal H_s,\mathcal H_t,\mathcal H_{s+t}\) be positive reproducing-kernel Hilbert spaces on the same set, with

\[
K_{s+t}(x,y)=K_s(x,y)K_t(x,y).
\tag{1}
\]

Write \(k_x^{(u)}=K_u(\cdot,x)\). On the span of kernel vectors define

\[
\Delta k_x^{(s+t)}=k_x^{(s)}\otimes k_x^{(t)}.
\]

Equation (1) says that this map preserves every Gram matrix. It therefore extends to an isometry

\[
\Delta:\mathcal H_{s+t}\longrightarrow
\mathcal E:=\mathcal H_s\widehat\otimes\mathcal H_t.
\]

Its adjoint \(M=\Delta^*\) acts on simple tensors by pointwise multiplication:

\[
M(f\otimes g)(x)=f(x)g(x).
\]

Consequently

\[
M\Delta=I,\qquad P=\Delta M=\Delta\Delta^*,\qquad
Q=I-P,
\]

where \(P\) and \(Q\) are orthogonal projections, with \(\operatorname{Ran}Q=\ker M\). In particular, \(M\) is a coisometry; it is not an isometry of the full tensor space when \(\ker M\ne0\).

Define the enriched space and the retained decomposition map by

\[
\Sigma'=\mathcal H_{s+t}\oplus\ker M,\qquad
\mathcal U\Psi=(M\Psi,Q\Psi).
\tag{2}
\]

Then \(\mathcal U\) is unitary, with the exact inverse

\[
\mathcal U^*(f,\eta)=\Delta f+\eta.
\tag{3}
\]

Indeed, \(\|M\Psi\|^2+\|Q\Psi\|^2=\|P\Psi\|^2+\|Q\Psi\|^2=\|\Psi\|^2\), and (3) proves surjectivity. This retains every original tensor degree of freedom. Pointwise multiplication is the first coordinate of a lossless unitary decomposition.

The same argument works for normalized kernel vectors if the normalization preserves (1). One must not infer the identity merely by adding kernel parameters unless the actual chosen kernel family satisfies (1), including its constants.

## 2. Explicit compact example: dimensions 18 = 10 + 8

Take the homogeneous polynomial space \(\mathcal H_m=\operatorname{Sym}^m(\mathbb C^3)\), realized as degree-\(m\) polynomials with orthonormal basis

\[
e_\alpha^{(m)}(Z)=\sqrt{m!/\alpha!}\,Z^\alpha,
\qquad |\alpha|=m.
\]

Its kernel is \((Z\cdot\overline W)^m\). Thus \(\dim\mathcal H_1=3\), \(\dim\mathcal H_2=6\), and \(\dim\mathcal H_3=10\). The full tensor space has dimension \(18\), and \(\ker M\) has dimension \(8\).

For \(|\gamma|=3\), the isometry is explicitly

\[
\Delta e_\gamma^{(3)}
=\sum_{i:\gamma_i>0}\sqrt{\gamma_i/3}\,
e_{\mathbf e_i}^{(1)}\otimes e_{\gamma-\mathbf e_i}^{(2)}.
\tag{4}
\]

Each displayed vector has norm one because \(\sum_i\gamma_i=3\). Distinct \(\gamma\) give disjoint orthogonal tensor coordinates. Conversely,

\[
M\big(e_{\mathbf e_i}^{(1)}\otimes e_\beta^{(2)}\big)
=\sqrt{(\beta_i+1)/3}\,e_{\beta+\mathbf e_i}^{(3)}.
\tag{5}
\]

An explicit orthonormal basis for the eight-dimensional remainder follows degree by degree:

* For each of the six multi-indices \(\gamma=2\mathbf e_i+\mathbf e_j\), \(i\ne j\), put \(a=e_{\mathbf e_i}^{(1)}\otimes e_{\mathbf e_i+\mathbf e_j}^{(2)}\), \(b=e_{\mathbf e_j}^{(1)}\otimes e_{2\mathbf e_i}^{(2)}\). The remainder vector is \(a/\sqrt3-\sqrt{2/3}\,b\); the retained product vector is \(\sqrt{2/3}\,a+b/\sqrt3\).
* For \(\gamma=(1,1,1)\), call its three tensor coordinates \(a,b,c\). The product vector is \((a+b+c)/\sqrt3\); the two remainder vectors are \((a-b)/\sqrt2\) and \((a+b-2c)/\sqrt6\).
* The three multi-indices \(3\mathbf e_i\) contribute no remainder.

Together, these are eighteen orthonormal vectors. Thus (2) is an explicit \(18\)-dimensional unitary coordinate change, not a rank-\(10\) model of an \(18\)-dimensional state space.

In chosen finite orthonormal bases, \(|\det\mathcal U|=1\). A phase convention for one output basis vector can make the coordinate determinant exactly one. This fixes the orientation/phase of the identification; it is not a new spectral identity. An infinite-dimensional ordinary determinant requires separate hypotheses and is not implied by unitarity.

## 3. The full self-adjoint generator and its effective resolvent

If \(H_{\mathcal E}\) is a self-adjoint generator on the full tensor space, the retained generator is

\[
H=\mathcal U H_{\mathcal E}\mathcal U^*
=\begin{pmatrix}A&B\\ B^*&D\end{pmatrix}
\quad\text{on }\mathcal H_{s+t}\oplus\ker M.
\tag{6}
\]

For bounded \(H_{\mathcal E}\), these blocks are unambiguous and \(A,D\) are self-adjoint. For unbounded generators, the decomposition must also respect the operator domain; one sufficient framework is self-adjoint \(A,D\), bounded \(B\), and domain \(\operatorname{Dom}A\oplus\operatorname{Dom}D\). Otherwise the block display is only formal until domain compatibility is proved.

Write \(R_D(z)=(zI-D)^{-1}\), and for \(\operatorname{Im}z\ne0\) define the Schur operator

\[
S(z)=zI-A-BR_D(z)B^*.
\tag{7}
\]

Under the stated bounded-block hypotheses, Gaussian elimination gives

\[
(zI-H)^{-1}=
\begin{pmatrix}
S^{-1}&S^{-1}BR_D\\
R_DB^*S^{-1}&R_D+R_DB^*S^{-1}BR_D
\end{pmatrix}.
\tag{8}
\]

The retained product sector therefore sees the effective term \(BR_D(z)B^*\). The off-diagonal blocks do not alter the identity \(M\Delta=I\), but they generally alter the spectral resolvent through this term. For \(y=\operatorname{Im}z>0\),

\[
\operatorname{Im}S(z)
=y\left(I+BR_D(z)^*R_D(z)B^*\right)>0.
\tag{9}
\]

Thus adjointness gives the correct sign mechanism while retaining all remainder contributions.

In finite dimensions, the full determinant identity is

\[
\det(zI-H)=\det(zI-D)\det S(z),
\tag{10}
\]

and logarithmic differentiation gives

\[
\operatorname{Tr}(zI-H)^{-1}
=\operatorname{Tr}R_D(z)+
\operatorname{Tr}\left(S(z)^{-1}[I+BR_D(z)^2B^*]\right).
\tag{11}
\]

Equations (10)--(11) show precisely how the remainder and its coupling contribute to a spectral determinant. Infinite-dimensional versions require trace-class or explicitly regularized determinant hypotheses; finite-dimensional algebra alone cannot establish those hypotheses.

## 4. What this supplies for the arithmetic proof

This construction proves lossless enriched-state closure and its adjoint identity. It gives a rigorous place to retain the full tensor remainder and a precise block resolvent calculation. It also explains why a previous objection based on keeping only the ten-dimensional multiplication image would not apply to this eighteen-dimensional enriched construction.

To identify its generator with the completed zeta function, one still needs an arithmetic rule defining \(H_{\mathcal E}\), the required infinite-dimensional domain and trace estimates, and an identity linking its full resolvent trace to \(G'/G\). A concrete sufficient local target is the trace-power identity in `enriched-state-moment-map.md`, equation (8). Equivalently, one can prove the corresponding full determinant identity with the remainder factor and the Schur term included. Unitary retention of \(\ker M\) makes that target well-defined; it does not determine the generator's spectrum by itself.
