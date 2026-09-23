# Adjoint of the Measure-Derived Dual Return

This evaluates the positive degree-preserving map D_3 already constructed in
`../tex/main-dual-map-reproduction-preservation.tex`, equations (finiteD) and
(finiteiso). No independent dual pairing or return coefficient is supplied.
The finite calculation concerns the common section range of degrees at most
three. It does not identify the full arithmetic radial germ with that range.

## 1. Pairings from the Same Signed Kernel

Use the existing signed expression and its section measures:

\[
K_\varepsilon(z,w)=(1+\varepsilon\langle z,w\rangle)^{3\varepsilon},
\quad d\mu_-={2\over\pi^2}dV\ \text{on }|z|<1,
\quad d\mu_+={20\over\pi^2}(1+|z|^2)^{-6}dV.
\]

Take inner products linear in the second entry. For a multi-index alpha of
degree m<=3 the previously evaluated monomial moments are

\[
w^-_\alpha=\int|z^\alpha|^2d\mu_-
 ={2\alpha!\over(m+2)!},\qquad
w^+_\alpha=\int|z^\alpha|^2d\mu_+
 ={\alpha!(3-m)!\over6}.
\]

Distinct monomials are orthogonal by angular integration. Thus
\(\langle f,g\rangle_\pm=\sum_\alpha w^\pm_\alpha\bar f_\alpha g_\alpha\).
For the axial channels z1^m these weights are, respectively,

\[
(w^-_m)=(1,1/3,1/6,1/10),\qquad
(w^+_m)=(1,1/3,1/3,1).
\]

The factors of the source's positive degree-preserving map are therefore

\[
q_m=\sqrt{w^-_\alpha/w^+_\alpha}
=\sqrt{\frac{12}{(m+2)!(3-m)!}},\quad
(q_m^2)=(1,1,1/2,1/10),\quad (\Pi f)_\alpha=q_m f_\alpha.
\]

The ratio is independent of the choice of alpha at a given degree. Positivity
fixes the phase convention for this particular map.

## 2. Evaluate the Adjoint, Rather Than Postulate It

For finite sections, every integral and sum below converges. Calculate

\[
\begin{aligned}
\langle\Pi f,g\rangle_+
 &=\sum_\alpha w^+_\alpha q_m\bar f_\alpha g_\alpha\\
 &=\sum_\alpha w^-_\alpha\bar f_\alpha(g_\alpha/q_m)
 =\langle f,\Pi^\dagger g\rangle_-,
\end{aligned}
\]

so the actual adjoint is

\[
\boxed{(\Pi^\dagger g)_\alpha=g_\alpha/q_m.}
\]

On the common source range, Pi^dagger Pi=I and Pi Pi^dagger=I on the target.
On the entire ball section space, D_3^dagger D_3 is instead the projection
onto degrees <=3, as the original manuscript already states.

This is also a direct cross-kernel calculation. With a^-_alpha=1/w^-_alpha,

\[
L(z,w)=\sum_{|\alpha|\le3}q_m a^-_\alpha z^\alpha\bar w^\alpha,
\quad
(\Pi f)(z)=\int L(z,w)f(w)d\mu_-(w),
\]
\[
(\Pi^\dagger g)(w)=\int\overline{L(z,w)}g(z)d\mu_+(z).
\]

The latter integral evaluates to the coefficient formula above. Moreover,

\[
\int L(z,w)\overline{L(v,w)}d\mu_-(w)=K_+(z,v),
\]
\[
\int\overline{L(z,w)}L(z,u)d\mu_+(z)=K_-^{\le3}(w,u).
\]

Thus the two reproducing kernels are factorizations using the same forward
cross-kernel and its calculated adjoint. They are not unrelated data.

The faithful tensor encoding Pi in the same source has exactly the same
calculation, replacing 3 by d(m)=3 ceil(m/3) in the target moments and using
the source's specified grade assignment. On that admitted Hilbert section
space the isometry extends by completion. Neither that encoding nor the
finite calculation automatically admits every formal arithmetic radial germ.

## 3. Insert the Existing Root Character

The already calculated packet has

\[
c=c_s(t)=e^{(s-1/2)t},\qquad
d=\bar c^{-1},\qquad c\bar d=1.
\]

Here c and d are the existing entries of `arithmeticPacketFrame`, not new
coefficients. For the forward action A_s=c Pi, the same evaluation gives

\[
\langle A_sf,g\rangle_+
=\langle f,\bar c\Pi^\dagger g\rangle_-,
\quad
\boxed{A_s^\dagger=\bar c\Pi^\dagger,\qquad
A_s^\dagger A_s=|c|^2I.}
\]

The existing reciprocal packet return instead evaluates to

\[
R_s^{\rm rec}=\bar d\Pi^\dagger=c^{-1}\Pi^\dagger,
\qquad R_s^{\rm rec}A_s=I.
\]

Consequently, on any one nonzero forward mode,

\[
A_s^\dagger A_sf=R_s^{\rm rec}A_sf
\quad\Longleftrightarrow\quad |c|^2=1
\quad\Longleftrightarrow\quad\operatorname{Re}s=\tfrac12
\qquad(t\ne0).
\]

This compares two evaluated returns from the same kernel, measures, and
packet. It does not introduce a freely chosen adjoint. Pure geometric
conversion closes unconditionally on its source range; the scale action
has the displayed squared-modulus factor in its adjoint return.

## 4. One Coupled Graph Projection

In the measure-normalized monomial frames, Pi sends the source basis vector
to the target basis vector. The orthogonal projection onto their joint graph,
in the target/source order, is

\[
P=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad P^\dagger=P,\quad P^2=P.
\]

In unnormalized section notation its blocks are
\(\frac12\left(\begin{smallmatrix}P_+&\Pi\\\Pi^\dagger&P_-^{\le3}\end{smallmatrix}\right)\).
It includes the cross blocks connecting the two readings.

Let the existing scalar character act on the whole joint mode, not on only
one of its two readouts: A=cP. Then direct matrix multiplication gives

\[
\boxed{A^\dagger A=|c|^2P,\qquad
A^\dagger A-P=(e^{(2\operatorname{Re}s-1)t}-1)P.}
\]

Requiring this adjoint return to reproduce the reference joint kernel P
therefore forces Re(s)=1/2 at nonzero scale. This does not follow merely
from P^2=P: the geometric graph remains a graph when both components of a
state are multiplied by the same c. State transport preserving that graph
and transport preserving its positive norm are distinct evaluated statements.

## 5. Identify the Arithmetic Root Readout

This step uses the existing arithmetic root type, not a new admitted-root
subtype. For a root rho, write f_rho for `arithmeticKernelReadout (rootVector rho)`.
Its constant coefficient is one. The degree-zero moments and conversion
factor above are all one, so the common section readout is

\[
Jf=\bigl([f]_0,[f]_0\bigr),\qquad Jf_\rho=(1,1)=v_0.
\]

This is an observable of the formal response. It does not claim that the
whole radial germ is an integrable holomorphic section, or that J is
injective on sums of root states.

Let S denote the already implemented `noncompactKernelResponseStep`. For
every iteration n, evaluate the same scaled-root input:

\[
(k_n,f_n)=S^n\bigl(k,J_K(V(t)e_\rho)\bigr),\qquad
k_n(0)=1,\qquad [f_n]_0=c_\rho(t).
\]

Here J_K is the existing `arithmeticKernelReadout`, V is `rootScale`, and
c_rho(t) is the existing packet entry, not a new coefficient. Consequently

\[
\boxed{Jf_n=A_\rho(t)v_0,\qquad
A_\rho(t)^\dagger Jf_n=|[f_n]_0|^2v_0.}
\]

These are the forward identification and the evaluated positive adjoint
return for each actual arithmetic root. They now hold in Lean without a
root-admission, covariance, or return premise.

The requested identification with the maintained kernel coefficient is
more specific:

\[
A_\rho(t)^\dagger Jf_n=k_n(0)v_0
\quad\Longleftrightarrow\quad
|[f_n]_0|^2=k_n(0)
\quad\Longleftrightarrow\quad
\operatorname{Re}\rho=\tfrac12\quad(t\ne0).
\]

Lean proves this equivalence, but not its left-hand equality for every
arithmetic root. In the implemented S, the kernel component depends only
on the input kernel, not on the response. Thus its calculated value one
does not, by itself, identify it with the adjoint-return coefficient.
This identifies the exact missing equation in this representation, not
a need to preserve a larger packet or a full Gram matrix. It also does
not rule out a stronger joint realization of T_K.

The earlier manuscript's `thm:generated` and `thm:rootcovariance` assert
that the root scale action is admitted kernel-preserving transport. Their
graph-coordinate identities supply a forward intertwining, while the
norm argument additionally uses that admission. The forward equality
just proved does not supply the positive-return equality automatically.

## 6. Formal Scope

`KernelDualAdjoint.lean` checks the actual axial moment values, their positive
conversion factors, the adjoint pairing, the unscaled return, both scaled
returns, the coupled graph-matrix calculation, and the arithmetic-root
constant-readout identification at every iteration. It introduces no root
admission axiom, new arithmetic-root definition, or independently specified
pairing. The full multi-index and integral formulas above are written proofs;
the Lean module uses the already formalized angular/radial moments.

The arithmetic root's forward scalar readout and its adjoint return are
now identified with this explicit section calculation. Equating that
adjoint return to the maintained kernel reference at every root remains
unproved. No definition has been changed to make that equality automatic.
