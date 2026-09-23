# Arithmetic adjoint factors, determinant one, and compatible limits

Date: 2026-09-17. Two constructions must be distinguished. The logarithmic Hankel construction below is an exact recursive algorithm whose all-size positive pivots remain unproved. The shifted quadratic Jensen construction is unconditional for every shift, because the uniform Turán theorem has already been proved. Both are built from theta moments, without inserting zeta-zero locations.

## 1. Arithmetic inputs and their recursion

Let

\[
 G(w)=\sum_{n\ge0}a_nw^n,\qquad a_n=\frac{M_n}{(2n)!}>0,
 \qquad\frac{G'(w)}{G(w)}=\sum_{n\ge0}(-1)^nc_nw^n.
\]

Writing \(r_n=(-1)^nc_n\), the coefficients are defined exactly by

\[
 r_n=\frac{(n+1)a_{n+1}-\sum_{k=1}^na_kr_{n-k}}{a_0}.
\]

For \(\epsilon\in\{0,1\}\), put

\[
 B_d^{(\epsilon)}=(c_{i+j+\epsilon})_{0\le i,j<d},\qquad
 \Delta_d^{(\epsilon)}=\det B_d^{(\epsilon)},\quad \Delta_0^{(\epsilon)}=1.
\]

For example, with \(x_j=a_j/a_0\),

\[
\begin{aligned}
 c_0&=x_1,\\
 c_1&=x_1^2-2x_2,\\
 c_2&=x_1^3-3x_1x_2+3x_3,\\
 c_3&=x_1^4-4x_1^2x_2+2x_2^2+4x_1x_3-4x_4.
\end{aligned}
\]

These are moment formulas, not assumptions of positivity. The previously proved quadratic inequality gives \(c_0,c_1>0\). It does not, by itself, establish \(\Delta_2^{(0)}>0\) or \(\Delta_2^{(1)}>0\), much less every higher determinant.

## 2. Exact LDL recursion and the positive-pivot obligation

Fix \(\epsilon\), temporarily omit it from the notation, and write \(b_{ij}=c_{i+j+\epsilon}\). The following recursion is algebraically valid as long as the preceding pivots are nonzero. Define a unit lower-triangular matrix \(L\), with \(L_{jj}=1\), and real pivots \(h_j\) by

\[
 \boxed{\ h_j=b_{jj}-\sum_{k<j}|L_{jk}|^2h_k,\qquad
 L_{ij}=\frac{b_{ij}-\sum_{k<j}L_{ik}h_k\overline{L_{jk}}}{h_j}
 \quad(i>j).\ }
\]

All quantities are real in the present problem, but the adjoint notation makes the factor identity explicit. Direct multiplication proves

\[
 B_d=L_dD_dL_d^*,\qquad D_d=\operatorname{diag}(h_0,\ldots,h_{d-1}),
 \qquad h_j=\frac{\Delta_{j+1}}{\Delta_j}.
\]

Thus \(B_d>0\) if and only if \(h_0,\ldots,h_{d-1}>0\). This is the exact step that an all-size arithmetic proof must establish; merely computing the recursion does not establish its signs.

When the pivots are positive, define the upper-triangular factor

\[
 \boxed{\ R_d=D_d^{1/2}L_d^*,\qquad B_d=R_d^*R_d.\ }
\]

The entries and diagonal of every leading block depend only on the preceding moment data. Hence \(R_d\) is the leading principal block of \(R_{d+1}\).

Equivalently, the extension can be expressed by an explicit Schur step. Write

\[
 B_{d+1}=\begin{pmatrix}B_d&b_d\\b_d^*&c_{2d+\epsilon}\end{pmatrix},
 \qquad b_d=(c_{d+\epsilon},\ldots,c_{2d-1+\epsilon})^{\mathsf T}.
\]

Given \(B_d=R_d^*R_d>0\), put

\[
 v_d=(R_d^*)^{-1}b_d,\qquad
 h_d=c_{2d+\epsilon}-\|v_d\|^2.
\]

If \(h_d>0\), then

\[
 \boxed{\ R_{d+1}=
 \begin{pmatrix}R_d&v_d\\0&\sqrt{h_d}\end{pmatrix},\qquad
 R_{d+1}^*R_{d+1}=B_{d+1}.\ }
\]

This identifies the precise residual inequality at each step. It is not replaced by a choice of branch for a square root.

## 3. A determinant-one normalization that preserves nesting

The scalar normalization

\[
 \widehat B_d=\Delta_d^{-1/d}B_d,
 \qquad \widehat R_d=\Delta_d^{-1/(2d)}R_d
\]

has determinant one, but usually destroys leading-block compatibility. Its normalized blocks can nest only if \(\Delta_d^{1/d}\) is independent of \(d\): comparison of the nonzero first diagonal entry already forces every scalar normalizer to agree. Equivalently, all pivots would have to equal the same positive constant.

A pivot congruence avoids this problem. Under positive pivots, define

\[
 \boxed{\ S_d=R_dD_d^{-1/2},\qquad
 A_d=D_d^{-1/2}B_dD_d^{-1/2}=S_d^*S_d.\ }
\]

The matrix \(S_d\) is upper unitriangular, so

\[
 \det S_d=1,\qquad \det A_d=1.
\]

Both \(S_d\) and \(A_d\) are leading principal blocks of their successors. Every leading principal determinant of every \(A_d\) equals one. Explicitly,

\[
 (S_d)_{ij}=\sqrt{\frac{h_i}{h_j}}\,\overline{L_{ji}}
 \quad(i\le j),\qquad (S_d)_{ii}=1.
\]

This gives the exact endpoint identity

\[
 B_d=D_d^{1/2}S_d^*S_dD_d^{1/2}.
\]

It also supplies compatible determinant-one paths:

\[
 S_d(t)=I+t(S_d-I),\qquad A_d(t)=S_d(t)^*S_d(t),\qquad0\le t\le1.
\]

Their unitriangular diagonals prove \(\det S_d(t)=\det A_d(t)=1\), and invertibility proves \(A_d(t)>0\). The positive-pivot hypothesis is still essential to the arithmetic endpoint identity. A path constructed only after asserting those signs would not prove the missing signs.

### Signed and zero pivots

If the pivots are merely nonzero, let

\[
 E_d=|D_d|^{1/2},\qquad J_d=\operatorname{diag}(\operatorname{sign}h_j),
 \qquad R_d=E_dL_d^*,\qquad S_d=R_dE_d^{-1}.
\]

Then \(S_d\) remains unitriangular with determinant one, but the exact identity is

\[
 \boxed{\ E_d^{-1}B_dE_d^{-1}=S_d^*J_dS_d,\ }
\]

not \(S_d^*S_d\). Replacing \(\sqrt{h_j}\) by a complex square root does not remove this signature: taking an ordinary adjoint replaces its squared magnitude by \(|h_j|\).

A determinant-one factor is therefore available even for an indefinite form, but its Gram identity retains the signature matrix. Requiring determinant one and a positive-adjoint Gram factor at every leading block is equivalent to proving every positive pivot. A determinant of positive sign at just one dimension does not exclude two or more negative pivots.

A zero pivot requires a separate rank-aware factorization; division by it is invalid. Positive semidefinite finite matrices admit rectangular Gram factors, but their singular Gram forms cannot be normalized to determinant one by invertible congruence. In the actual all-size target, the existing logarithmic-moment theorem plus nonpolynomiality of \(G\) shows that all-size semidefiniteness would imply all-size definiteness: all zeros would be negative, infinitely many distinct reciprocal zeros would support the moment measure, and a nonzero polynomial cannot vanish at every support point. Thus the strict-pivot formulation does not weaken the full target for this particular \(G\). It remains conditional on the unproved all-size positivity.

## 4. Explicit logarithmic-Hankel factors in dimension two

For either \(\epsilon\), write

\[
 B_2^{(\epsilon)}=\begin{pmatrix}a&b\\b&c\end{pmatrix},
 \quad a=c_\epsilon,\quad b=c_{\epsilon+1},\quad c=c_{\epsilon+2},
 \quad\Delta=ac-b^2.
\]

Whenever \(a>0\) and \(\Delta>0\), all factors are explicit:

\[
 D_2=\operatorname{diag}(a,\Delta/a),\qquad
 R_2=\begin{pmatrix}\sqrt a&b/\sqrt a\\0&\sqrt{\Delta/a}\end{pmatrix}.
\]

Under the compatible pivot normalization, put \(t=b/\sqrt\Delta\). Then

\[
 \boxed{\ S_2=\begin{pmatrix}1&t\\0&1\end{pmatrix},\qquad
 A_2=\begin{pmatrix}1&t\\t&1+t^2\end{pmatrix}=S_2^*S_2.\ }
\]

If the factor itself must be self-adjoint, an explicit positive determinant-one factor is

\[
 \boxed{\ P_2=\frac1{\sqrt{t^2+4}}
 \begin{pmatrix}2&t\\t&t^2+2\end{pmatrix},\qquad
 P_2=P_2^*>0,\quad P_2^2=A_2,\quad\det P_2=1.\ }
\]

These identities follow by multiplication. The path obtained by replacing \(t\) by \(\tau t\), \(0\le\tau\le1\), gives a self-adjoint positive path from the identity with determinant one at every point.

The remaining arithmetic inputs are precisely \(c_0c_2-c_1^2>0\) and \(c_1c_3-c_2^2>0\). An independent certificate for either inequality makes the corresponding factor construction unconditional at that finite size. The formulas alone do not certify either determinant.

For the current revision, the independent exact certificate in [check_adjoint_factor_certificate.py](../scripts/check_adjoint_factor_certificate.py), with [stored results](../results/adjoint-factor-certificate.json), now proves both three-by-three blocks positive, and hence these two-by-two leading blocks. Its integration and LDL calculation were independently reproduced without modifying its files. For the positively scaled blocks with entries \(100^{i+j+\epsilon}c_{i+j+\epsilon}\), the three pivots exceed respectively \((1/10,13/100,3/100)\) for \(\epsilon=0\) and \((9/100,7/100,1/125)\) for \(\epsilon=1\). The unscaled pivot at index \(j\) is the scaled pivot divided by \(100^{2j+\epsilon}\). Thus the formulas above, and their three-dimensional recursive extensions, are unconditional at these certified sizes. No higher-size sign follows automatically.

## 5. Why self-adjoint factors do not generally preserve leading blocks

The distinction between an adjoint Gram factor and a self-adjoint factor matters for compatibility. Suppose Hermitian factors were nested,

\[
 P_{d+1}=\begin{pmatrix}P_d&v\\v^*&p\end{pmatrix},
 \qquad A_d=P_d^2,
\]

and their squared Gram forms also nested. The leading block of \(P_{d+1}^2\) is \(P_d^2+vv^*\), so nesting forces \(v=0\). If every positive \(P_d\) additionally has determinant one, induction gives \(P_d=I\) for every \(d\).

Thus a nontrivial compatible moment construction should use \(A_d=S_d^*S_d\) with triangular \(S_d\), rather than imposing \(S_d=S_d^*\) as an additional leading-block constraint. Self-adjoint square roots exist separately at each finite dimension but generally do not nest. Already the preceding example has \((P_2)_{00}=2/\sqrt{4+t^2}\neq1=P_1\) when \(t\neq0\).

The nested triangular array also does not automatically define a bounded or closed operator on unweighted \(\ell^2\). Each column is finite, so it defines a map on finitely supported sequences, but its rows need not be square summable. This domain question must be addressed separately from finite determinant identities. The Cauchy bounds on \(c_n\) do give a bounded Hilbert--Schmidt extension for the unnormalized factor after a sufficiently strong geometric weighting of the coefficient space; its adjoint then refers to that stated weighted Hilbert structure. There is no ordinary infinite determinant merely because every finite triangular block has determinant one.

## 6. An unconditional determinant-one adjoint family for every shift

The uniform theta theorem proves

\[
 \gamma_n=\frac{n!M_n}{(2n)!}>0,\qquad
 \gamma_{n+1}^2-\gamma_n\gamma_{n+2}>0\quad(n\ge0).
\]

Define directly from these coefficients

\[
 m_n=-\frac{\gamma_{n+1}}{\gamma_{n+2}},\qquad
 r_n=\frac{\sqrt{\gamma_{n+1}^2-\gamma_n\gamma_{n+2}}}{\gamma_{n+2}}>0.
\]

No zero locations enter this definition. Newton's identities for the monic polynomial associated with
\(J^{2,n}(x)=\gamma_n+2\gamma_{n+1}x+\gamma_{n+2}x^2\)
give its Hermite matrix as

\[
 H_{2,n}=2\begin{pmatrix}1&m_n\\m_n&m_n^2+r_n^2\end{pmatrix},
 \qquad\det H_{2,n}=4r_n^2.
\]

Normalize it by the explicit positive scalar:

\[
 A_n=\frac{H_{2,n}}{2r_n}.
\]

Then the following adjoint factor is unconditional for every \(n\ge0\):

\[
 \boxed{\ S_n=
 \begin{pmatrix}r_n^{-1/2}&m_nr_n^{-1/2}\\0&r_n^{1/2}\end{pmatrix},
 \qquad A_n=S_n^*S_n,\qquad\det S_n=\det A_n=1.\ }
\]

The factor's positive self-adjoint counterpart is also explicit:

\[
 \boxed{\ P_n=\frac{A_n+I}{\sqrt{\operatorname{tr}A_n+2}},
 \qquad P_n=P_n^*>0,\quad P_n^2=A_n,\quad\det P_n=1.\ }
\]

For any positive two-by-two \(A\) with determinant one, Cayley–Hamilton gives \(A^2-(\operatorname{tr}A)A+I=0\), hence \((A+I)^2=(\operatorname{tr}A+2)A\), proving this formula without choosing eigenvectors.

There is an explicit determinant-one path for each shift:

\[
 S_n(\tau)=
 \begin{pmatrix}r_n^{-\tau/2}&\tau m_nr_n^{-\tau/2}\\0&r_n^{\tau/2}\end{pmatrix},
 \qquad A_n(\tau)=S_n(\tau)^*S_n(\tau),\qquad0\le\tau\le1.
\]

It starts at the identity and ends at the stated factor, and \(\det S_n(\tau)=\det A_n(\tau)=1\). The formula \(P_n(\tau)=(A_n(\tau)+I)/\sqrt{\operatorname{tr}A_n(\tau)+2}\) supplies a positive self-adjoint determinant-one path as well.

These are an infinite family indexed by the shift of a quadratic polynomial. They are not the growing logarithmic-Hankel blocks \(B_d^{(\epsilon)}\), and must not be substituted for those blocks in the all-size closure theorem.

### Preferred pivot normalization for the shifted quadratic family

The same Hermite matrix has pivots \(2\) and \(2r_n^2\). The pivot congruence therefore gives a simpler factorization. Define

\[
 \tau_n=\frac{m_n}{r_n}
 =-\frac{\gamma_{n+1}}{\sqrt{\gamma_{n+1}^2-\gamma_n\gamma_{n+2}}},
 \qquad E_n=\operatorname{diag}(\sqrt2,\sqrt2\,r_n).
\]

Then

\[
 \boxed{\ \widetilde A_n=E_n^{-1}H_{2,n}E_n^{-1}
 =\begin{pmatrix}1&\tau_n\\\tau_n&1+\tau_n^2\end{pmatrix},\qquad
 \widetilde S_n=\begin{pmatrix}1&\tau_n\\0&1\end{pmatrix}.\ }
\]

The positive factor and polar unitary are

\[
 \boxed{\ \widetilde P_n=\frac1{\sqrt{\tau_n^2+4}}
 \begin{pmatrix}2&\tau_n\\\tau_n&\tau_n^2+2\end{pmatrix},\qquad
 \widetilde U_n=\frac1{\sqrt{\tau_n^2+4}}
 \begin{pmatrix}2&\tau_n\\-\tau_n&2\end{pmatrix}.\ }
\]

Direct multiplication proves every required identity:

\[
 \widetilde S_n^*\widetilde S_n=\widetilde A_n=\widetilde P_n^2,
 \quad\widetilde P_n^*=\widetilde P_n>0,
 \quad\widetilde U_n^*=\widetilde U_n^{-1},
 \quad\widetilde S_n=\widetilde U_n\widetilde P_n.
\]

All four determinants equal one. Replacing \(\tau_n\) by \(t\tau_n\), \(0\le t\le1\), preserves the identities and gives paths starting at the identity. These preferred factors have the additional advantage that each upper-triangular factor has diagonal entries one.

Since \(0<\gamma_{n+1}^2-\gamma_n\gamma_{n+2}<\gamma_{n+1}^2\), we have \(|\tau_n|>1\) for every shift. This will also exclude an unsupported infinite Fredholm determinant below.

## 7. Actual direct-sum operators and their adjoints

Use the preferred pivot-normalized blocks on the fixed positive Hilbert space

\[
 \mathcal K=\ell^2(\mathbb N_0;\mathbb C^2).
\]

Define

\[
 (\mathsf S v)_n=\widetilde S_nv_n,\qquad
 \operatorname{Dom}\mathsf S=
 \left\{v\in\mathcal K:\sum_n\|\widetilde S_nv_n\|^2<\infty\right\}.
\]

It is densely defined because it contains all finitely supported sequences, and closed by coordinatewise convergence of its graph. Testing against finitely supported vectors and then using square summability gives exactly

\[
 (\mathsf S^*v)_n=\widetilde S_n^*v_n,\qquad
 \operatorname{Dom}\mathsf S^*=\left\{v\in\mathcal K:
 \sum_n\|\widetilde S_n^*v_n\|^2<\infty\right\}.
\]

The adjoint Gram operator is

\[
 \boxed{\ \mathsf A=\mathsf S^*\mathsf S=\bigoplus_{n\ge0}\widetilde A_n,\qquad
 \operatorname{Dom}\mathsf A=\left\{v\in\mathcal K:
 \sum_n\|\widetilde A_nv_n\|^2<\infty\right\}.\ }
\]

To check the domain equality, the nontrivial inclusion follows from

\[
 \sum_n\|\widetilde S_nv_n\|^2
 =\sum_n\langle v_n,\widetilde A_nv_n\rangle
 \le\left(\sum_n\|v_n\|^2\right)^{1/2}
 \left(\sum_n\|\widetilde A_nv_n\|^2\right)^{1/2}.
\]

Thus the stated domain of the direct sum lies in \(\operatorname{Dom}\mathsf S\), and its image lies in \(\operatorname{Dom}\mathsf S^*\). The opposite inclusion is immediate. The operator \(\mathsf A\) is positive self-adjoint, as a direct sum of positive self-adjoint finite matrices.

Similarly,

\[
 \boxed{\ \mathsf P=\bigoplus_{n\ge0}\widetilde P_n,\qquad
 \operatorname{Dom}\mathsf P=\left\{v\in\mathcal K:
 \sum_n\|\widetilde P_nv_n\|^2<\infty\right\}.\ }
\]

It is positive self-adjoint, \(\operatorname{Dom}\mathsf P=\operatorname{Dom}\mathsf S\), and \(\mathsf P^2=\mathsf A\), including equality of domains. Thus \(\mathsf P=|\mathsf S|\).

The polar unitary

\[
 \mathsf U=\bigoplus_{n\ge0}\widetilde U_n
\]

is bounded and unitary on all of \(\mathcal K\), and

\[
 \boxed{\ \mathsf S=\mathsf U\mathsf P,\qquad
 \mathsf U^{-1}=\mathsf U^*,\qquad
 \mathsf S^*\mathsf S=\mathsf P^2=\mathsf A.\ }
\]

Every complete finite block cutoff of all four operators has determinant one. In fact, every scalar leading cutoff of \(\mathsf S\) and \(\mathsf A\), including odd-dimensional cutoffs, has determinant one. For \(\mathsf P\) and \(\mathsf U\), an odd cutoff has determinant \(2/\sqrt{4+\tau_n^2}<1\); only complete block cutoffs have determinant one. This distinction is required by the self-adjoint nesting obstruction in Section 5.

No ordinary Fredholm determinant of \(\mathsf S\) is available from these identities. Let \(e_{n,2}\) be the second coordinate vector in block \(n\). It is a weakly null orthonormal sequence, and

\[
 \|(\mathsf S-I)e_{n,2}\|=|\tau_n|>1.
\]

Thus \(\mathsf S-I\) cannot be compact, and in particular is not trace class. If it is unbounded, that already excludes a compact operator; if bounded, the displayed sequence proves noncompactness directly.

Nor do \(\mathsf A\) or \(\mathsf P\) have compact resolvent. In each positive determinant-one block, at least one eigenvalue is at most one. Eigenvectors from distinct blocks are orthogonal, yielding infinitely many spectral directions in a bounded interval. Their nonreal resolvents therefore cannot be compact or Hilbert--Schmidt.

These are unconditional operators for the proved shifted-quadratic family. No identity between a spectral determinant of these direct sums and \(F\) has been proved, and their resolvent behavior already distinguishes them from the required compact-resolvent zero operator.

## 8. Exact status

The arithmetic recursion and Schur residuals identify the missing all-size signs. Under positive pivots, pivot congruence produces nested determinant-one adjoint factors and paths. Signed pivots produce an indefinite adjoint identity instead, and do not close the positivity gap.

For every shifted degree-two Jensen polynomial, the needed positivity is already proved. Its explicit triangular factors, positive self-adjoint factors, determinant-one paths, direct-sum adjoints, and polar unitary are therefore actual unconditional constructions. Their scope is stated by the endpoint matrix identities, and does not extend to an unproved zeta spectral correspondence.
