# Characteristic Calculation for the Joint Kernel

This calculation keeps one signed kernel, one response generator, and one
spectral coordinate. It derives the finite-mode characteristic determinant
from the existing generator. It also derives the completed arithmetic scalar
from a single lattice heat trace, retaining the earlier manuscript's compact
band and Gaussian-lattice realizations. The equality of that scalar with a
global characteristic determinant is identified precisely below, not assumed.

## 1. Kernel and Shared Constraint

The kernel in `ExactKernelReproduction.lean` is

\[
K_\varepsilon(z,w)=(1+\varepsilon\langle z,w\rangle)^{3\varepsilon},
\qquad \varepsilon\in\{-1,+1\}.
\]

The two signs use the same Hermitian overlap. The existing response calculation
gives a single packet character and its determinant-one completion:

\[
c_s(t)=e^{(s-1/2)t},\qquad
W_s(t)=\operatorname{diag}\left(c_s(t),\overline{c_s(t)}^{-1},
\overline{c_s(t)}/c_s(t)\right).
\]

The affine action of this very matrix is `arithmeticChartAction`, not a newly
chosen isometry. Its calculated overlap is

\[
\langle A_{s,t}z,A_{s,t}w\rangle
=e^{(2\operatorname{Re}s-1)t}z_1\bar w_1
 +e^{-(2\operatorname{Re}s-1)t}z_2\bar w_2.
\]

For a fixed nonzero real t, shared overlap preservation is equivalent to
simultaneous preservation of both signed kernel readings, and to
Re(s)=1/2. `ArithmeticKernelReturn.lean` proves these equivalences for the same
packet. This is an origin-fixing chart calculation, not a construction of the
full manifolds or a global spectral domain. In particular it constrains the
real part of s but does not select its imaginary part.

## 2. Characteristic Factor from the Response Jet

The already implemented operator is

\[
\mathcal D(F,G)=\left(G,\frac14(\mathcal C F+F)\right),
\qquad 4\mathcal D^2-I=\mathcal C\oplus\mathcal C.
\]

Here C is `kernelResponseCasimir` and D is `kernelScaleGenerator`. This is the
formal response-jet operator, not a completed whole-state T_K on a Hilbert
space. Fix a nonzero mode with C f = lambda f. Direct evaluation gives

\[
\mathcal D(af,bf)=\left(bf,\frac{\lambda+1}{4}af\right).
\]

Thus, in the basis (f,0),(0,f), its matrix and characteristic determinant are

\[
D_\lambda=\begin{pmatrix}0&1\\(\lambda+1)/4&0\end{pmatrix},
\qquad
\boxed{p_\lambda(s)=\det\bigl((s-\tfrac12)I-D_\lambda\bigr)
 = (s-\tfrac12)^2-\frac{\lambda+1}{4}
 =\frac{4s(s-1)-\lambda}{4}.}
\]

This is a determinant calculation, not the assignment of a desired scalar
function. `responseBandMatrix_action` connects the matrix to the existing
generator; `responseBand_embedding_injective` checks that the normalized mode
gives a faithful two-dimensional realization, and
`responseBandCharacteristic_formula` calculates its determinant.

On the real Casimir axis write lambda=-1-4 tau^2, with tau real. Then

\[
p_\tau(s)=(s-\tfrac12)^2+\tau^2
 =(s-\tfrac12-i\tau)(s-\tfrac12+i\tau).
\]

Every root of this factor preserves the two signed readings under the existing
packet action. Conversely every real tau provides such a local factor. Both
statements are formalized in `JointKernelCharacteristic.lean`; neither uses
arithmetic zeros as its input spectrum. More precisely,
`dual_preservation_iff_band_characteristic_root` proves that the simultaneous
signed-kernel restriction is equivalent to being a root of some real-frequency
band factor. It has not yet picked a discrete subcollection of those factors.

For finitely many specified modes the characteristic product is

\[
F_m(s)=\prod_{j=1}^m\left((s-\tfrac12)^2+\tau_j^2\right).
\]

Its roots are exactly the union of the displayed mode roots. The finite product
theorem does not obtain the frequencies or their multiplicities from the
arithmetic factor. At tau=0 the formal two-component matrix has a nilpotent
part; its full Jordan block is not a positive-unitary realization. A completed
unitary domain must address this separately. No such completion is asserted by
the finite formal determinant calculation.

## 3. The Global Determinant That Would Assemble the Modes

On a joint invariant operator domain, the squared-frequency operator would be

\[
L=-\frac{\mathcal C+I}{4}.
\]

If this realization is nonnegative self-adjoint and (L+I)^{-1} is trace class,
the normalized Fredholm characteristic function is well defined by

\[
\boxed{F_{\rm joint}(s)=
\det\left[I+\left((s-\tfrac12)^2-1\right)(L+I)^{-1}\right].}
\]

It equals one at s=3/2. For eigenvalues tau_j^2 of L, counted with their
actual multiplicities, the determinant is

\[
F_{\rm joint}(s)=\prod_j
\frac{\tau_j^2+(s-\tfrac12)^2}{\tau_j^2+1}.
\]

Trace-class summability gives locally uniform convergence. A zero is then a
genuine spectral event, not a chosen label. The whole hyperbolic radial
operator has continuous spectrum; its mere availability is not a construction
of this discrete joint realization. The displayed operator formula specifies
what must be assembled, not an already constructed operator in the Lean code.

## 4. Recovering the Two Arithmetic Factors

The earlier `main-grassroots-drk-spectral-closure.tex`, Sections 5--7, supplies
two further realizations: compact scalar radial bands with positive shifted
eigenvalues (ell+1)^2, and the Gaussian denominator lattice Z[i]. We retain
those source realizations here; their selection from the abstract DRK is not
re-proved by the finite characteristic calculation above.

For the compact radial realization, A_+ u_ell=(ell+1)^{-1}u_ell, so

\[
\det{}_2(I+sA_+)=\prod_{n=1}^\infty(1+s/n)e^{-s/n}.
\]

The [reciprocal Gamma product](https://dlmf.nist.gov/5.8.E2) evaluates this as

\[
D_+(s):=s e^{(\gamma+\log\pi)s}\det{}_2(I+sA_+)
=\frac{\pi^s}{\Gamma(s)}.
\]

This uses the full scalar radial-band operator induced by the compact metric,
not the finite-dimensional cubic-section reproducing projection. Those are
different operators derived or constructed from the kernel.

For the denominator realization, let p range over Gaussian prime ideals and
Q_s e_p=(Np)^{-s}e_p. On Re(s)>1 this is trace class. Unique factorization gives

\[
D_-(s):=\det(I-Q_s)=\prod_p(1-(Np)^{-s}),\qquad
D_-(s)^{-1}=\sum_{[q]\in(\mathbb Z[i]\setminus0)/\mathbb Z[i]^\times}
 |q|^{-2s}=\zeta_{\mathbb Q(i)}(s).
\]

Thus the source block construction computes an **inverse** determinant:

\[
\frac1{D_+(s)D_-(s)}=\pi^{-s}\Gamma(s)\zeta_{\mathbb Q(i)}(s).
\]

This distinction matters: zeros of its continued inverse are not automatically
kernel vectors of the original block pencil, which was defined on Re(s)>1.

## 5. A Single Heat-Trace Derivation of the Completed Scalar

Use the same Gaussian lattice and define

\[
\vartheta(t)=\sum_{q\in\mathbb Z[i]}e^{-\pi t|q|^2}.
\]

For Re(s)>1, absolute convergence justifies termwise integration. The four
units account for the factor 1/4, and the substitution u=|q|^2 t gives

\[
\frac14\int_0^\infty(\vartheta(t)-1)t^{s-1}\,dt
=\sum_{[q]}\int_0^\infty e^{-\pi t|q|^2}t^{s-1}\,dt
=\pi^{-s}\Gamma(s)\sum_{[q]}|q|^{-2s}.
\]

The Gamma evaluation is the [scaled Gamma integral](https://dlmf.nist.gov/5.9.E1).
Here the two factors arise from one summed heat integral, rather than from
multiplication of independently named functions.

Self-duality of this covolume-one lattice gives
vartheta(t)=t^{-1}vartheta(1/t), the squared specialization of the
[theta transformation](https://dlmf.nist.gov/20.7.E32). Split at t=1 and substitute
u=1/t below one. The integral becomes

\[
\frac14\left[\int_1^\infty(\vartheta(t)-1)
 (t^{s-1}+t^{-s})\,dt+\frac1{s-1}-\frac1s\right].
\]

Consequently the scalar obtained from this one heat trace is

\[
\boxed{\Xi_{\rm heat}(s)=\frac14+
\frac{s(s-1)}4\int_1^\infty(\vartheta(t)-1)
 (t^{s-1}+t^{-s})\,dt.}
\]

Exponential decay of the theta tail, uniformly against powers of t on compact
s-sets, makes this entire. The formula directly gives reflection symmetry,
reality, and Xi_heat(0)=Xi_heat(1)=1/4. On Re(s)>1 it equals
s(s-1)pi^{-s}Gamma(s)zeta_Q(i)(s), so continuation identifies the same entire
scalar. The numerical check evaluates the theta integral independently of
Gamma and zeta. This analytic derivation is written mathematics, not a Lean
formalization of the infinite integral.

## 6. Exact Identification Still to Establish

To make the completed scalar the characteristic function of the jointly
constrained kernel, the needed equality, with fixed normalization, is

\[
\boxed{F_{\rm joint}(s)=\frac{\Xi_{\rm heat}(s)}{\Xi_{\rm heat}(3/2)}.}
\]

There is a direct way to prove this without defining the frequencies from the
arithmetic zeros. Construct L on the actual joint kernel domain and calculate
its resolvent trace. On Re(s)>1 the required identity is

\[
\begin{aligned}
(2s-1)\operatorname{Tr}(L+(s-\tfrac12)^2I)^{-1}
={}&\frac1s+\frac1{s-1}-\log\pi+\psi(s)\\
&-\sum_p\sum_{k\ge1}(\log Np)(Np)^{-ks}.
\end{aligned}
\]

The left side is the logarithmic derivative of the normalized characteristic
determinant. The right side is the logarithmic derivative of the heat-derived
arithmetic scalar. Equality on that half-plane plus their matching value at
3/2 gives equality there, then everywhere by analytic continuation. This is
the equation in which the compact and noncompact contributions must be
consumed together by the same operator, rather than merely appearing in a
product formula.

The present calculation proves the local characteristic factors and derives
the scalar heat formula from the retained lattice realization. It does not
construct this L or prove the displayed resolvent-trace identity. In
particular, defining the eigenvalues of L to be the zeta-zero ordinates would
not supply the requested derivation from the kernel.
