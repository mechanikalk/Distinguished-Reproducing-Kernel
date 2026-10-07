# Arithmetic states and the magnitude contradiction

Subsequent results are in [gram-window-progress.md](gram-window-progress.md):
the coefficient-four estimate below strengthens to coefficient eight, and
the all-mode arithmetic window now extends to X = 2.1.

This follows the proposed path from a zero to an admissible state, then to a
norm contradiction. The exclusion estimate is sound and is now checked in
[SpectralExclusion.lean](SpectralExclusion.lean). The ordinary Picard
Eisenstein construction fails the required boundary test. The strongest
existing local alternatives are the native resolvent pencil and the faithful
packet covariance; both have specific arithmetic obligations still open.

A smaller contribution to Lamzouri is available without solving those
obligations: an explicit positive remainder associated with nonreal pairs,
expressed as a Gram Schur complement. No new zero proportion or proof of RH
is claimed here. Mathematical deductions below are distinguished from
existing Lean results and inspected manuscript claims.

## The exclusion statement and its domain

Let \(D\subset H\) be a complex linear domain, and \(T:D\to H\) a
linear operator symmetric on that domain. Self-adjointness is sufficient,
but the estimate uses only reality of \(\langle v,Tv\rangle\):

\[
|\operatorname{Im}\lambda|\,\|v\|
\leq\|Tv-\lambda v\|\qquad(v\in D).
\]

Indeed, the imaginary part of \(\langle v,Tv-\lambda v\rangle\) is
\(-\operatorname{Im}\lambda\,\|v\|^2\); Cauchy–Schwarz gives the bound.
The explicit domain prevents a formal differential solution outside the
Hilbert space from being used as an eigenvector.

For \(\rho=\beta+i\gamma\), there are three normalizations:

| Operator parameter | Absolute imaginary part |
| --- | --- |
| \(z_\rho=(\rho-1/2)/i\) | \(|\beta-1/2|\) |
| \(\mu_\rho=\rho(1-\rho)\) | \(2|\gamma|\,|\beta-1/2|\) |
| \(\lambda_\rho=4\rho(\rho-1)\) | \(8|\gamma|\,|\beta-1/2|\) |

Normalized domain vectors with residual tending to zero force the relevant
parameter to be real. In the last two rows assume \(\gamma\ne0\).
`SpectralExclusion.lean` checks the general residual bound, exact and
approximate eigenparameter reality, the first normalization's critical-line
consequence, the Casimir imaginary-part calculation, and the resolvent
residual identity. It does not construct arithmetic states.

## The Picard boundary test

The source inputs are [Bao et al., equations (1.13), (1.19), (2.27),
(3.9), (4.16), (4.22)](https://arxiv.org/pdf/0909.4299v4). Write their
parameter as \(\sigma\), their cusp height as \(y=e^{-2\phi}\), and
\(\Lambda_K(w)=\pi^{-w}\Gamma(w)\zeta_{\mathbb Q(i)}(w)\),
\(\Lambda_\chi(w)=(4/\pi)^{(w+1)/2}\Gamma((w+1)/2)L(w,\chi_{-4})\).
Their constant term is

\[
E_\sigma^{\rm const}(y)=A(\sigma)y^\sigma+B(\sigma)y^{2-\sigma},
\quad A(\sigma)=4\zeta_{\mathbb Q(i)}(\sigma),
\]
\[
B(\sigma)=4\zeta_{\mathbb Q(i)}(\sigma)
\frac{\Lambda_K(2-\sigma)\Lambda_\chi(3-2\sigma)}
     {\Lambda_K(\sigma)\Lambda_\chi(2\sigma-1)}.
\]

The following boundary conclusions are our deductions from those formulas.
The metric volume in a cusp with compact cross-section is proportional to
\(y^{-3}dy\). Hence \(y^a\) is square integrable as \(y\to\infty\)
exactly when \(\operatorname{Re}a<1\). This is a quotient cusp, with a
different volume calculation from the full ball's radial boundary.

Resolve the apparent zero-over-zero before substituting a zeta zero:

\[
B(\sigma)=\frac{4\pi^\sigma}{\Gamma(\sigma)}
\frac{\Lambda_K(2-\sigma)\Lambda_\chi(3-2\sigma)}
     {\Lambda_\chi(2\sigma-1)}.
\]

At a nonreal Gaussian zeta zero \(\rho\), \(0<\Re\rho<1\), the numerator
is nonzero: \(\Re(2-\rho)>1\), \(\Re(3-2\rho)>1\), and the Euler
products do not vanish there. See [DLMF 25.15](https://dlmf.nist.gov/25.15)
for the Dirichlet factor and [25.10](https://dlmf.nist.gov/25.10) for zeta.
The denominator may vanish; that gives a pole, not a zero of this coefficient.
Therefore:

* \(A(\rho)=0\) removes the square-integrable branch \(y^\rho\).
* The nonintegrable branch \(y^{2-\rho}\) survives, or its coefficient has
  a pole. The corresponding Laurent coefficient of the constant term
  retains this branch. Identifying it with the leading Laurent coefficient
  of the full family would require an additional comparison of pole orders.

The standard completion makes the same issue transparent. Put
\(\mathcal Z(\sigma)=\Lambda_K(\sigma)\Lambda_\chi(2\sigma-1)\)
and multiply the meromorphic family by
\(\pi^{-\sigma}\Gamma(\sigma)\Lambda_\chi(2\sigma-1)/4\).
Its constant term becomes
\(\mathcal Z(\sigma)y^\sigma+\mathcal Z(2-\sigma)y^{2-\sigma}\).
At \(\sigma=\rho\), the first coefficient vanishes and the second is
nonzero. This normalization does not remove the nonintegrable branch.

Thus substituting a zero into this constant-term formula does not supply
the desired nonzero Hilbert-domain state. At a regular value, a nonintegrable
constant term already prevents the full automorphic function from being
square integrable, by averaging over the compact cusp cross-section and
Cauchy–Schwarz. A proposed higher-order residue construction would need
analysis of the full meromorphic family; the constant term alone does not
exclude every such regularization.

There is also a parameter mismatch to resolve. The Picard eigenvalue is
\(\sigma(\sigma-2)\); matching the manuscript's \(4s(s-1)\) uses
\(\sigma=2s\) or its Weyl reflection. The first coefficient then contains
\(\zeta_{\mathbb Q(i)}(2s)\), not \(\zeta_{\mathbb Q(i)}(s)\).
The constant-term formula is useful arithmetic data, but its zeros and poles
cannot be identified with the requested self-adjoint spectrum.

## Windowing cannot manufacture the required states

On the comparison space \(L^2(\mathbb R,dy)\), take \(H=-i\partial_y\),
\(a=\beta-1/2\), and \(\psi=\eta e^{(a+i\gamma)y}\), with
\(\eta\in C_c^1(\mathbb R)\). Direct differentiation and integration by
parts give the exact identity

\[
\|(H-(\gamma-ia))\psi\|^2
=\int |\eta'|^2e^{2ay}\,dy
=a^2\|\psi\|^2+\|(e^{ay}\eta)'\|^2.
\]

If the support lies in an interval of length \(L\), the Dirichlet
Poincaré inequality strengthens the relative bound to
\(a^2+\pi^2/L^2\). Enlarging windows can remove the last term, but not
the off-axis floor \(a^2\). This calculation is analytic, not yet in Lean.
The included diagnostics check its sharp first-order example; they are not
experiments with arithmetic zeros.

The manuscript's radial logarithmic coordinate is a half-line. Scalar
momentum on that half-line has unequal deficiency indices, so it has no
self-adjoint extension. The second-order Casimir, the positive square root
of \(-\mathcal C_- -I\), or a justified two-channel scattering construction are appropriate objects
to investigate. The full-line comparison above does not establish such a
construction. See [Stone, section 4.2](https://people.physics.illinois.edu/stone/bookmaster.pdf).

## What the actual tangent Q gives on sections

For the canonical unweighted section lift of \(g_t=e^{tQ}\), the checked
carrier relation \(Q^2=-I\) gives \(g_{2\pi}=I\). The section rule
\(U_tk_x=k_{g_tx}\) and section density then give \(U_{2\pi}=I\).
Continuity of the kernel proves strong continuity first on sections and
then on their dense span. Its Stone generator consequently has spectrum
in \(\mathbb Z\). This is our deduction using the existing
[section extension](/Users/socrates/projects/physics/fpl/v2/Drk/Papers/DistinguishedReproducingKernel/KernelSectionExtension.lean:79).

For the balanced rotation, inverse pullback acts on \(z_1^az_2^b\) with
frequency \(b-a\). The finite degree-three compact section space has
frequencies among \(-3,\ldots,3\); the holomorphic noncompact space has
integer degree weights. A fiber character must be retained and can shift
these frequencies. No whole-space quadratic is asserted. This conclusion
concerns this specific geometric lift, not the complete DRK state evolution.
The tangent rotation alone therefore does not identify a generator whose
eigenvalues are the zeta ordinates.

## The existing native resolvent route and a quantitative extension

[NativeResolventRoot.lean:36](/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/root-packet-proof/lean/NativeResolventRoot.lean:36)
already constructs a nonzero domain vector from a singular compact pencil.
Its inputs are a domain-valued resolvent \(R:H\to D\), the identity
\((T-\mu_0)R=I\), compactness of its underlying Hilbert operator, and
singularity of \(I-(\mu-\mu_0)R\). It derives \(v=Ru\ne0\) and
\(Tv=\mu v\). The positive native norm and critical-line consequence
are also calculated there. These are actual conditional Lean theorems.

[UnboundedResolvent.lean:88](/Users/socrates/projects/physics/fpl/v2/selberg-zeta/SelbergZeta/UnboundedResolvent.lean:88)
proves self-adjointness with equality of adjoint domains from an injective
symmetric bounded resolvent. [KernelDeterminant.lean:23](/Users/socrates/projects/physics/fpl/v2/selberg-zeta/SelbergZeta/KernelDeterminant.lean:23)
constructs an entire spectral product from a symmetric square-integrable
kernel. Neither supplies the concrete arithmetic kernel or identifies its
determinant with the completed Gaussian zeta function.

Here is a quantitative extension that allows finite approximations without
silently assuming a limiting eigenvector. Put \(a=\mu-\mu_0\),
\(P=I-aR\), \(\|u\|=1\), and \(v=Ru\). Then

\[
(T-\mu)v=Pu,\qquad 1\leq |a|\,\|v\|+\|Pu\|.
\]

For a finite-rank approximation \(R_N\), suppose
\(\|(I-aR_N)u\|\leq\varepsilon_N\) and
\(\|R-R_N\|\leq\delta_N\). Set
\(q_N=\varepsilon_N+|a|\delta_N<1\). Then \(v\ne0\), and

\[
\boxed{|\Im\mu|\leq
\frac{\|(T-\mu)v\|}{\|v\|}
\leq\frac{|a|q_N}{1-q_N}.}
\]

For \(\mu=\rho(1-\rho)\), divide the right side by \(2|\Im\rho|\)
to bound \(|\Re\rho-1/2|\). The residual identity is checked in Lean;
this full finite-approximation estimate is an analytic derivation, tested
on a synthetic finite operator. A small determinant alone does not provide
the required normalized near-null vector or operator-norm tail bound.
Those must be calculated from the same arithmetic operator.

### A determinant class that must be corrected

The older monograph explicitly claims an
[entire determinant of order zero](/Users/socrates/projects/physics/fpl/papers/compact-dual-monograph-near-final/tex/chapters/ch1_foundations_status.tex:215)
and an [arithmetic determinant identity](/Users/socrates/projects/physics/fpl/papers/compact-dual-monograph-near-final/tex/chapters/ch6_compact_dual_limit.tex:412).
These claims are incompatible if “order zero” has its stated conventional
entire-function meaning. This diagnostic does not assume RH.

For nontrivial zeros, \(|\rho(1-\rho)|\sim|\Im\rho|^2\).
The [Riemann–von Mangoldt count](https://www-users.cse.umn.edu/~garrett/m/complex/notes_2021-22/12c_counting_zeros.pdf)
therefore requires at least order \(\sqrt L\log L\) zeros, counting
multiplicity, in the transformed disk of radius \(L\). The two-to-one
map \(\rho\mapsto\rho(1-\rho)\) changes constants, not this exponent.
The zero divisor has convergence exponent at least \(1/2\), whereas a
nonzero entire function of order zero has exponent zero. Multiplication
by a nowhere-zero completion factor cannot repair the divisor mismatch.

A successful normal resolvent with exactly the arithmetic divisor would
instead have eigenvalue magnitudes on the scale \((\log n/n)^2\), up to
constants. Trace-class or Hilbert–Schmidt determinant machinery is a
plausible class to investigate; superpolynomial decay is not compatible
with this spectral count. This does not construct the resolvent.

The source also has an unresolved construction issue: its displayed
degree-one finite packet is a Gram matrix of rank at most three. A fixed
degree \(k\) gives rank at most \(\binom{k+2}{2}\). An explicit increasing
degree limit, its weights, and convergence estimates are required. The
source distinguishes this native operator from the CP² Laplacian, so that
Laplacian's known spectrum is not a substitute.

## The faithful covariance route already present locally

The [faithful packet note](/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/scripts/faithful-packet-README.md:8)
constructs a compact smooth test packet whose transform has no zeros in
the arithmetic strip. Its manuscript derives a covariance \(C_g(t)\)
detecting every arithmetic zero, and states that subexponential growth of
this covariance is sufficient for confinement. This exploration inspected
that construction and its scope statements; it did not reprove the entire
explicit-formula argument or rerun its numerical certificates.

One global identity
\(C_g(t)=\langle F,U(t)F\rangle\) for a unitary group would give
\(|C_g(t)|\leq\|F\|^2=C_g(0)\), and thus the desired magnitude argument.
This avoids assigning an individual Hilbert eigenvector to every root.
The identity must hold for all times with the same packet, norm and action.

The [compact local orbit construction](/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/scripts/compact-kernel-orbit-README.md:9)
uses the actual tower \(H^0(\mathbb{CP}^2,\mathcal O(3n))\) and supplies
local covariance matches at certified widths \(X=1,2\). It also reports
two self-adjoint boundary phases with identical local covariance and all
local derivatives but different global continuation. Therefore matching
every local jet does not establish the global arithmetic identity.

For confinement alone, there is a weaker sufficient target. Suppose each
width \(X\) has a local unitary realization matching \(C_g(t)\) for
\(|t|<X-1/2\), with \(\|F_X\|^2=C_g(0)\), and such widths are
unbounded. Every fixed \(t\) then lies in some matching interval, so
\(|C_g(t)|\leq C_g(0)\). The operators at different widths need not be
identified to obtain this scalar bound. Likewise, pointwise matching errors
tending to zero and a uniform bound on \(\|F_X\|\) suffice.

This observation does not remove the arithmetic problem: the existing local
construction requires an independently proved all-mode positivity estimate
at each width, presently supplied only for the stated widths. It also does
not construct the one common DRK action. Width compatibility remains
necessary when claiming that stronger realization. It does show that phase
uniqueness need not be solved first for the scalar confinement argument.

An approximate all-time identity has a quantitative version: if
\(C_g(t)=\langle F,U(t)F\rangle+E(t)\) and
\(|E(t)|\leq A e^{\delta |t|}\) with \(\delta\geq0\), the faithful packet growth criterion
would imply \(|\Re\rho-1/2|\leq\delta\) for every root. A
subexponential error would suffice for critical-line confinement. These
are conditional deductions from that criterion, not established error bounds.

A precise operator target is already written in the
[prime-edge compression condition](/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/tex/main-zeta-gamma-zero-shift-herglotz.tex:5274):
\(J_E R_X=P_X U_XJ_\Gamma T_X\), with isometric embeddings, an orthogonal
projection and the same unitary action. Proving this identity gives the
whole prime-family Bessel bound. Determinant one for each individual
transfer does not prove the family bound. The local orbit construction is
not currently a supplier of the native resolvent \(R_N\) above.

## A finite remainder contribution to Lamzouri

Use the notation of the [earlier remainder exploration](README.md).
Let \(V\) contain all distinct real features and the \(g_z\) features
of the nonreal conjugate pairs. The operator is
\(A=\sum_{\rm real}m_x f_xf_x^*+
2\sum_{\rm pairs}m_z(g_zg_z^*-h_zh_z^*)\).
The last flag trace is exactly

\[
a_L=\operatorname{tr}((I-P_V)A)
=-2\sum_{\rm pairs}m_z\|(I-P_V)h_z\|^2.
\]

Retaining this term in the already derived slack identity gives

\[
\boxed{n\geq2M-S+4\sum_{\rm pairs}m_z\ell_z,\qquad
\ell_z=\|(I-P_V)h_z\|^2.}
\]

The full operator-distance remainder can also be retained. This is a
mathematical deduction; the Fourier specialization and trace identity are
not yet Lean theorems in this folder.

For a basis of features \(v_1,\ldots,v_d\) spanning \(V\), set
\(G_{ab}=\langle v_a,v_b\rangle\), \(b_a=\langle v_a,h_z\rangle\).
Then

\[
\ell_z=\|h_z\|^2-b^*G^{-1}b
=\frac{\det\begin{pmatrix}G&b\\b^*&\|h_z\|^2\end{pmatrix}}{\det G}.
\]

For nonzero \(\eta\) and finitely many distinct complex labels, the
Fourier features are linearly independent: a vanishing combination gives
an entire exponential polynomial vanishing on a positive-measure set;
the identity theorem and its Vandermonde derivative system force all
coefficients to vanish. Passing from each pair to \(g_z,h_z\) is an
invertible change of coordinates. Hence \(G\) is invertible and
\(\ell_z>0\) for each nonreal pair. This proves finite strictness,
without requiring an arithmetic eigenstate construction.

For \(z=x+iy\),
\(h_z=-i\eta(u)e^{-2\pi iux}\sinh(2\pi uy)\), so
\(\|h_z\|^2\geq4\pi^2y^2\int u^2\eta(u)^2du\).
If a quantitative Gram estimate gives \(\ell_z\geq\kappa\|h_z\|^2\),
then the counting gain is at least

\[
16\pi^2\kappa\left(\int u^2\eta(u)^2du\right)
\sum_{\rm pairs}m_z(\Im z)^2.
\]

One explicit finite supplier is the smallest eigenvalue \(\kappa\) of
the Gram matrix of all the features \(v_a,h_z\), each normalized to unit
norm. The squared distance of a normalized \(h_z\) from \(V\) is a
minimum of Gram quadratic forms whose \(h_z\) coefficient is one; their
coefficient norm is at least one. A lower bound \(G_{\rm normalized}
\succeq\kappa I\) therefore proves the claimed leakage bound.

There is no uniform \(\kappa\) from independence alone. Real features can
approximate \(h_z\) increasingly well. Projecting only onto a small block
gives an upper bound on full leakage, not a lower bound; omitted features
must be controlled. A strict but sublinear gain does not improve the
asymptotic proportion. The new diagnostics demonstrate both strict finite
leakage and its rapid reduction as features are added.

## Work that can be contributed next

1. Formalize the finite leakage identity and its Schur-complement expression
   against the paper's existing adapted basis. This has an exact statement
   and an existing finite proof structure. Establish novelty separately.
2. Seek lower bounds on the full relevant Gram complement, including the
   effect of omitted features; derive a scale sufficient for a counting gain.
3. For the stronger confinement route, extend the local arithmetic compression
   estimates to unbounded widths with uniform norm control, or prove an
   all-time faithful covariance identity. To realize one common DRK action,
   additionally construct the width compatibility; existing local matching
   does not supply it.
4. If pursuing the native determinant instead, first replace the incompatible
   order-zero claim, define the actual increasing-rank kernel approximants,
   and calculate their arithmetic characteristic coefficients. The exact
   resolvent lemma and quantitative residual test then become applicable.

The operator inequalities are ready for use. The research bottleneck is now
specified as an arithmetic construction or a uniform Gram estimate, rather
than another abstract existence theorem for a self-adjoint operator.

## Verification

`SpectralExclusion.lean` passed its standalone Lean check with warnings
treated as errors. Its nine dependency reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. The arithmetic statements in this note
are not imported as assumptions or axioms. The full repository check is
recorded separately in `path-project-check.log`: `make check` passed the
3,129-job build, all 67 check files and 837 dependency reports, and the
exact Python checks. [path-verification.json](path-verification.json)
records commands, results and artifact hashes. The exploration file is
outside the main import graph and has its own standalone check.

Run `python3 output/lamzouri-remainder/path_diagnostics.py` with NumPy to
reproduce [path-results.json](path-results.json). All assertions passed.
The synthetic Fourier example has one pair at \(\pm0.25i\). Adding zero,
two, and four real features reduces its leakage fraction from 1 to about
0.1114 and 0.01524. The Schur-complement and projection calculations agree
within \(1.7\times10^{-16}\). This demonstrates why finite strictness does
not supply a uniform arithmetic estimate. These are floating-point
diagnostics, not interval certificates or calculations of actual zeros.
