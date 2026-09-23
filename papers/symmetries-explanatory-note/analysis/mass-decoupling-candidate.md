# A mass-decoupling candidate at the null boundary

18 September 2026. This addresses decoupling from an existing mass-bearing
sector, rather than generating a mass or setting every mass to zero.

The candidate is a boundary limit in which the coupling to a twisting
sector vanishes while that sector retains its own operator and mass scale.
It uses the existing two-frame splitting. The identification of either
subspace with a physical mass-bearing sector is a hypothesis to test, not
an identification already made by the manuscript.

## The geometric splitting

Write \(z=rn\), \(n^\dagger n=1\), \(0<r<1\), and define

\[
\delta=1-r^2,\qquad Q=nn^\dagger,\qquad P=I-Q.
\]

The induced metric on the Hermitian complement of \(Z=(z,1)\) is

\[
G=I-zz^\dagger=P+\delta Q.
\]

At the ideal boundary, \(Q\) becomes the radical (the null direction) of
this Hermitian form, while \(P\) retains a positive norm. The splitting
depends on a chosen ball frame and is undefined at the center, where no
radial direction is distinguished. It is regular in a boundary collar.

The proposed physical assignment is that the mass-bearing twist acts in
the Q sector and influences the P sector through a cross-coupling. The
quantity to test is the cross-coupling, together with the response it
induces in P. A determinant becoming zero is insufficient by itself.

## A concrete family with genuine decoupling

Consider a pointwise response operator \(T_\delta\) self-adjoint for the
native Hermitian metric, \(T_\delta^\dagger G=GT_\delta\). In a basis
adapted to \(P\oplus Q\), this condition gives the form

\[
G=\begin{pmatrix}I&0\\0&\delta I\end{pmatrix},\qquad
T_\delta=\begin{pmatrix}A&\delta C^\dagger\\C&D\end{pmatrix},
\quad A=A^\dagger,\quad D=D^\dagger.
\]

Assume A, C, D have finite limits in this specified frame. Normalizing the
states with \(B=G^{1/2}=P+\sqrt\delta Q\) yields a self-adjoint operator
on a fixed positive Hilbert space:

\[
\boxed{H_\delta=BT_\delta B^{-1}
=\begin{pmatrix}A&\sqrt\delta C^\dagger\\
                 \sqrt\delta C&D\end{pmatrix}
\ \longrightarrow\ A\oplus D.}
\]

The massive block D survives. Its coupling to A switches off. The factor
\(\sqrt\delta\) follows from metric self-adjointness plus regularity of
the response, rather than from replacing D with a vanishing mass profile.
This is a candidate family, not a demonstrated regularity theorem for
the manuscript's complete dynamical operator.

For spectral parameter E outside the spectrum of D, eliminating Q gives
the exact effective operator

\[
H_{\mathrm{eff}}(E)=A+Sigma_\delta(E),\qquad
\boxed{\Sigma_\delta(E)=\delta C^\dagger(E-D)^{-1}C.}
\]

If the resolvent is uniformly bounded by \(1/\Delta\), then
\(\|\Sigma_\delta\|\leq\delta\|C\|^2/\Delta\to0\).
Thus the entire response transmitted through the massive sector
disappears. This is an exact Schur-complement calculation, not only
first-order perturbation theory. Near a pole of D the uniform bound
does not apply. [Feshbach–Schur reduction, Theorem 1.2](https://arxiv.org/abs/2105.02058).

For the elementary first-order block A=0, D=\(\mu>0\), C=\(g\in\mathbb R\),

\[
H_\delta=\begin{pmatrix}0&g\sqrt\delta\\g\sqrt\delta&\mu\end{pmatrix},
\qquad
\lambda_\pm=\frac{\mu\pm\sqrt{\mu^2+4g^2\delta}}2.
\]

Consequently \(\lambda_-\to0\), \(\lambda_+\to\mu\), with
\(\lambda_-=-g^2\delta/\mu+O(\delta^2)\). The massive sector remains
massive while its induced effect decouples. These are signed eigenvalues
of a first-order Hermitian block, not eigenvalues of a positive
mass-squared matrix. Interpreting them as physical masses requires a
specified Lorentz-covariant operator on compatible physical channels.
The two geometric frame entries must not be silently reinterpreted as
two particle flavors.

The limit is taken after normalization. Taking the quotient by the null
radical of G at the boundary instead discards Q. These are distinct
constructions; the decoupling calculation retains D as a separate sector.

## Does the native connection preserve the separation?

There is an explicit favorable transport sector. Hold the complex line
\([n_0]\) fixed and use \(z=r e^{i\phi}n_0\), with a fixed unit
\(v\perp n_0\). In the ambient Hermitian space with
\(J=\operatorname{diag}(1,1,-1)\), an orthonormal complement frame is

\[
e_P=(v,0),\qquad
e_Q=\frac{(e^{i\phi}n_0,r)}{\sqrt\delta}.
\]

For the induced connection \(\Omega_{ab}=e_a^\dagger J\,de_b\),

\[
\Omega(\partial_r)=0,\qquad
\Omega(\partial_\phi)=
\begin{pmatrix}0&0\\0&i/\delta\end{pmatrix}.
\]

Radial and Hopf-phase transport therefore preserve P and Q exactly.
Phase transport stays in Q and does not mix into P. This suggests the
specific candidate: a transverse P sector with dynamics restricted to,
or otherwise preserving, this splitting, isolated from a mass response
carried in Q. A phase connection by itself is not a proof of a rest-mass
mechanism; that physical assignment still has to be supplied.

The restriction matters. Consider the horizontal angular path
\(n(\theta)=(\cos\theta,\sin\theta)\) and
\(v(\theta)=(-\sin\theta,\cos\theta)\). Direct differentiation gives

\[
\Omega_{PQ}(\partial_\theta)=\frac1{\sqrt\delta}.
\]

The paper's metric has \(g_{\theta\theta}=4r^2/\delta\), so for a unit
tangent vector V along that path,

\[
\Omega_{PQ}(V)=\frac1{2r}\longrightarrow\frac12.
\]

This is a nonvanishing native mixing channel. Generic angular transport
does not satisfy the required isolation. Therefore the ideal boundary
alone does not guarantee mass decoupling. A candidate boundary dynamics
must preserve the P/Q splitting or suppress this angular transport.

## The resulting candidate

The concrete proposal is **a transverse sector isolated from the
mass-bearing twist by a preserved null-radical splitting**. A regular,
metric-self-adjoint response produces cross-coupling of order
\(\sqrt{1-|z|^2}\), and its induced response is of order \(1-|z|^2\),
while the massive block itself remains. Radial/Hopf transport preserves
the proposed separation; generic horizontal transport reconnects it.

No new degrees of freedom are introduced by this operator limit. Nor
does it establish gravitational shielding, removal of inertial mass
from a pre-existing massive state, or vanishing of a mass already present
in A. It removes the contribution mediated through D. Those distinctions
specify what this mass-decoupling candidate actually does.

The exact identities are checked by
`verification/check_mass_decoupling.py`, which writes
`verification/mass-decoupling-results.json`.
