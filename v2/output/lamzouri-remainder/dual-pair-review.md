# The dual-pair manuscript, Q, and the Fourier remainder

Review of [main-dual-pair.tex](/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/tex/main-dual-pair.tex),
focused on the operator and arithmetic arguments. This is a review of useful
connections, not a certification of every theorem in the manuscript.

The follow-up [zero-state path exploration](zero-state-path.md) carries out
the Picard boundary test, locates the existing native resolvent proof, and
derives a quantitative approximation criterion and a finite counting remainder.

## The actual Q and its self-adjoint counterpart

The general intrinsic tangent generator is defined in
[CommutatorSelection.lean:30](/Users/socrates/projects/physics/fpl/v2/Drk/Papers/NoFreeParameters/CommutatorSelection.lean:30):

\[
A=uv^*-vu^*,\qquad Q=A+\operatorname{tr}(A)I.
\]

The trace term is part of the definition. The double-commutator calculation
identifies this matrix with the stabilizer action on the tangent carrier.
[KernelJetGenerator.lean:89](/Users/socrates/projects/physics/fpl/v2/Drk/Papers/NoFreeParameters/KernelJetGenerator.lean:89)
proves \(Q^*=-Q\). On an admitted reproductive branch of the specified
construction, the adjacent statements in
[GlobalReturnSelection.lean:88](/Users/socrates/projects/physics/fpl/v2/Drk/Papers/NoFreeParameters/GlobalReturnSelection.lean:88)
and [line 100](/Users/socrates/projects/physics/fpl/v2/Drk/Papers/NoFreeParameters/GlobalReturnSelection.lean:100)
are precisely

\[
Q^*Q=I,\qquad Q^2=-Q^*Q=-I.
\]

They do not state \(Q^*Q=-I\). Here `conjTranspose` is the ordinary conjugate
transpose. The negative sign in the proof is outside the adjoint product.

The [quarter-return theorem](/Users/socrates/projects/physics/fpl/v2/Drk/Papers/NoFreeParameters/GlobalReturnSelection.lean:136)
proves \(e^{(\pi/2)Q}=Q\). Therefore the proposed self-adjoint logarithm has
an explicit form on this carrier:

\[
H_0=-iQ,\quad H_0^*=H_0,\quad H_0^2=I,\qquad
Q=e^{iH},\quad H=\frac\pi2H_0.
\]

Skewness alone gives self-adjointness of \(-iQ\); the square and quarter-return
identities use the reproductive branch. This is more specific than taking
an arbitrary unitary logarithm.

The literal [`CH2LieCommutators.Q`](/Users/socrates/projects/physics/fpl/v2/Drk/Papers/NoFreeParameters/CH2LieCommutators.lean:316)
is multiplication by \(i\), wrapped as a real-linear tangent map. Its
complex-linear version has \(H_0=I\). The
[`balancedGenerator`](/Users/socrates/projects/physics/fpl/v2/Drk/Papers/NoFreeParameters/CH2BalancedReturn.lean:38)
is \(\operatorname{diag}(i,-i)\), giving \(H_0=\operatorname{diag}(1,-1)\).
These finite carrier spectra do not supply the zeta ordinates. The induced
section-space representation need not satisfy the same quadratic; the local
jet code explicitly preserves this distinction.

## The Casimir supplies a different spectral candidate

The useful manuscript object is the radial Casimir, not the reproducing
projection. The manuscript already distinguishes them at
[line 345](/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/tex/main-dual-pair.tex:345).
Its proposed radial self-adjoint realization has

\[
\sigma(\mathcal C_-)=(-\infty,-1],\qquad
\mathcal C_-\Phi_\nu=\nu(\nu+2)\Phi_\nu.
\]

Once that realization and spectrum are established, functional calculus gives

\[
H_{\rm rad}=\tfrac12\sqrt{-\mathcal C_- -I}.
\]

This is positive and self-adjoint. Its generalized spectral parameter is
\(|\tau|/2\) when \(\nu=-1+i\tau\). Under \(\nu=2s-2\), that is the
ordinate in \(s=1/2+i\tau/2\). The radial spectrum is continuous; taking a
square root does not select a discrete set of zeros.

The spaces matter. The holomorphic Bergman RKHS, scalar geometric
\(L^2(\mathbb CH^2)\), its radial sector, and the compact section space
\(H^0(\mathbb CP^2,\mathcal O(3))\) are different representations.
The compact scalar bands \(\ell(\ell+2)\) belong to full scalar
\(L^2(\mathbb CP^2)\), not just the ten-dimensional section space.
The kernel can determine the geometry used to construct a scalar operator,
but transferring an operator identity requires the actual map between spaces.

The Casimir is a quadratic expression in a representation of the full Lie
algebra. It is not simply the square or logarithm of the single tangent
generator \(Q\). The local bracket and section-extension results are useful
components of that representation problem.

## The direct connection to Lamzouri's Fourier features

The manuscript's [boundary-character calculation](/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/tex/main-dual-pair.tex:926)
identifies

\[
\delta^{-\nu},\ \delta^{\nu+2}
\longleftrightarrow t^{s-1},\ t^{-s},\qquad
t=\delta^{-2},\quad \nu=2s-2.
\]

The logarithmic half-density map

\[
(Jf)(y)=e^{y/2}f(e^y)
\]

is unitary from \(L^2((0,\infty),dt)\) to \(L^2(\mathbb R,dy)\), since
\(dt=e^y\,dy\). On generalized Mellin characters it gives

\[
J(t^{s-1})=e^{(s-1/2)y},\qquad J(t^{-s})=e^{-(s-1/2)y}.
\]

Set \(z=(s-1/2)/i\). Taking \(y=-2\pi u\) and inserting the fixed window
\(\eta(u)\) gives precisely Lamzouri's feature
\(f_z(u)=\eta(u)e^{-2\pi iuz}\). An isometric implementation of the
coordinate scaling includes its Jacobian factor; the final feature norm is
fixed by \(\int\eta^2=1\). The unwindowed characters are generalized modes,
not `L²` vectors.

For \(s=\beta+i\gamma\), this character is
\(e^{(\beta-1/2)y}e^{i\gamma y}\). The critical line is where the growth
factor disappears. Off-line exponential growth is exactly the phenomenon
handled by the conjugate-pair features in the finite counting argument.
This is a concrete analytic bridge to the paper.

### The geometric measure introduces a calculable correction

The Mellin map above is not yet a unitary transform from the geometric radial
space. Its measure is \(x(1-x)^{-3}dx\). Directly substituting
\(\delta=1-x\), \(t=\delta^{-2}\), and \(y=\log t\) gives

\[
\frac{x}{(1-x)^3}dx
=\tfrac12(1-t^{-1/2})dt
=\tfrac12(1-e^{-y/2})e^y\,dy,\qquad y\geq0.
\]

Thus the exact geometric half-density includes an extra factor
\(\sqrt{(1-e^{-y/2})/2}\). It approaches a constant, but cannot be dropped
when claiming exact norm preservation.

The same coordinate calculation transforms the displayed differential
expression into

\[
\mathcal C_-=4(1-e^{-y/2})\frac{d^2}{dy^2}+4\frac d{dy}.
\]

At the boundary it approaches \(4(\partial_y^2+\partial_y)\). Conjugating
that limiting expression by the Mellin half-density gives
\(4\partial_y^2-1\), with eigenvalue
\(-1-4\gamma^2=4s(s-1)\) on the critical axis.

These are our algebraic deductions from the manuscript's formulas, not yet
Lean statements. They expose an explicit comparison problem: retain the
measure factor, the decaying operator correction, and the coefficients of
both boundary modes. Matching exponents alone does not identify the full
spectral transform. Any error estimate used for counting must survive the
sum over the zero configuration.

## The missing arithmetic theorem

The Gaussian theta transform and
\(\zeta_{\mathbb Q(i)}(s)=\zeta(s)L(s,\chi_{-4})\) supply arithmetic data.
They do not show that every zero belongs to the self-adjoint spectral
resolution. The manuscript itself records this limit at
[line 1031](/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/tex/main-dual-pair.tex:1031):
analytic continuation outside the unitary locus does not add parameters to
the spectrum.

The needed theorem in its normalization would be

\[
\zeta_{\mathbb Q(i)}(\rho)=0
\quad\Longrightarrow\quad
4\rho(\rho-1)\in\sigma(\mathcal C_-)
\]

for all nontrivial zeros. Reality of the spectral value would then force
\(\operatorname{Re}\rho=1/2\) for nonreal \(\rho\). Ordinary zeta zeros
are included in the Gaussian product in the critical strip. The character
identity, valid for arbitrary complex parameters, cannot replace this theorem.

An arithmetic quotient or automorphic construction could introduce discrete
spectra or an arithmetic scattering determinant. Its constant terms would
need calculation. A zeta factor in a scattering determinant can represent
resonances rather than self-adjoint eigenvalues; this distinction is essential.
The current Selberg package has reusable abstract operator results, but its
hyperbolic-plane geometry is not the CH² geometry of this manuscript.

## Turning the magnitude contradiction into a theorem to prove

The proposed exclusion mechanism is valid. For a self-adjoint operator \(H\),
put \(z_\rho=(\rho-1/2)/i=\gamma-i(\beta-1/2)\). If arithmetic supplies
\(0\ne\psi_\rho\in\operatorname{Dom}(H)\) satisfying
\(H\psi_\rho=z_\rho\psi_\rho\), reality of its quadratic form gives

\[
0=\operatorname{Im}\langle\psi_\rho,H\psi_\rho\rangle
=-(\beta-1/2)\|\psi_\rho\|^2.
\]

Equivalently, the unitary flow would give both
\(\|e^{itH}\psi_\rho\|^2=\|\psi_\rho\|^2\) and
\(\|e^{itH}\psi_\rho\|^2=e^{2t(\beta-1/2)}\|\psi_\rho\|^2\).
Their incompatibility off the critical line is exactly the desired magnitude
contradiction. This is not a use of the impossible identity \(Q^*Q=-I\).
It uses the actual skew-adjoint generator and its norm-preserving flow.

An exact eigenvector is stronger than necessary. Cauchy–Schwarz gives, for
every domain vector of any self-adjoint \(H\),

\[
\|(H-z)\psi\|\geq |\operatorname{Im}z|\,\|\psi\|.
\]

Thus arithmetic could instead supply normalized approximate eigenvectors
with residual tending to zero. For the manuscript's Casimir normalization,
\(\lambda_\rho=4\rho(\rho-1)\), the explicit target is

\[
\frac{\|(\mathcal C_- -\lambda_\rho)\psi\|}{\|\psi\|}
\geq 8|\gamma|\,|\beta-1/2|.
\]

A residual bound \(\varepsilon\) would already imply
\(|\beta-1/2|\leq\varepsilon/(8|\gamma|)\). A sequence with residual
tending to zero would exclude every off-axis nonreal zero. These are
conditional consequences, not a construction of such states.

### A direct domain test for the manuscript's modes

At \(\delta=1-x\to0\), the radial measure is asymptotic to
\(\delta^{-3}d\delta\). Consequently a power \(\delta^a\) is square
integrable at this endpoint exactly when \(\operatorname{Re}a>1\).
With \(\nu=2\rho-2\), the two exponents are \(2-2\rho\) and \(2\rho\).
For \(\beta>1/2\) the first branch fails this condition and the second
passes; for \(\beta<1/2\) their roles reverse. At \(\beta=1/2\) both
are borderline generalized modes, consistent with continuous spectrum.

The normalized solution regular at the origin is
\({}_2F_1(-\nu,\nu+2;2;-x/(1-x))\). Applying the
[hypergeometric connection formula](https://dlmf.nist.gov/15.8#E2), with
\(\gamma\ne0\), gives its boundary expansion

\[
\Phi_{-,\nu}
=A(\rho)\delta^{2-2\rho}(1+O(\delta))
+B(\rho)\delta^{2\rho}(1+O(\delta)),
\]
\[
A(\rho)=\frac{\Gamma(4\rho-2)}{\Gamma(2\rho)^2},\qquad
B(\rho)=\frac{\Gamma(2-4\rho)}{\Gamma(2-2\rho)^2}.
\]

This coefficient calculation is a deduction from the manuscript, not an
existing Lean result. In the nonreal critical strip all four gamma arguments
are nonreal. Since [gamma has no zeros and its poles are nonpositive
integers](https://dlmf.nist.gov/5.2), both coefficients are finite and nonzero.
The bare spherical mode therefore retains its nonintegrable branch off the
axis. Simply labeling it by a zeta zero does not create a domain vector.

This identifies a specific extension to investigate: construct an arithmetic
boundary or matching problem whose nonintegrable coefficient is a nonzero
factor times the relevant completed zeta function, or an equivalent vanishing
condition. Then prove cancellation at a zero, regularity at the other
endpoint, nontriviality, and membership in the same self-adjoint domain.
For a continuous spectral construction, replace domain eigenvectors by
normalized approximate states and prove the displayed residual tends to zero.
Either route would supply the input needed for the magnitude contradiction.

Windowing a formal character alone does not supply it. On the comparison
space \(L^2(\mathbb R,dy)\), let \(H=-i\partial_y\) and
\(\psi(y)=\eta(y)e^{(\rho-1/2)y}\) with a smooth compactly supported
window. Then
\((H-z_\rho)\psi=-i\eta'(y)e^{(\rho-1/2)y}\).
The cutoff introduces a calculable error; it must be estimated relative to
the state norm. This full-line translation operator is not yet identified
with the geometric radial operator or the induced DRK generator. Controlling
such errors under an actual intertwining map is a possible connection to the
retained-remainder project, but no quantitative implication between these
two defects has been established here.

### A concrete arithmetic construction to compare

[Bao et al., arXiv:0909.4299v4](https://arxiv.org/pdf/0909.4299v4)
construct Picard Eisenstein series for \(SU(2,1;\mathbb Z[i])\) on the same
complex-hyperbolic symmetric space. Their equations (1.13), (1.19) and
(1.20), writing their parameter as \(\sigma\), give

\[
\Delta E_\sigma=\sigma(\sigma-2)E_\sigma,\qquad
E_\sigma^{\rm const}=4\zeta_{\mathbb Q(i)}(\sigma)
\left[e^{-2\sigma\phi}
+\frac{Z(2-\sigma)}{Z(\sigma)}e^{-2(2-\sigma)\phi}\right],
\]
\[
Z(\sigma)=\zeta_{\mathbb Q(i)}^*(\sigma)\,
L^*(2\sigma-1,\chi_{-4}).
\]

Their constant-term proposition is the useful result here; the full
functional relation is stated as a conjecture in that version. This source
was inspected, not independently verified.

Our parameter comparison gives \(\sigma=2s\) (or its Weyl reflection)
to match \(4s(s-1)\). Thus the displayed Dedekind factor becomes
\(\zeta_{\mathbb Q(i)}(2s)\), not \(\zeta_{\mathbb Q(i)}(s)\).
Moreover, its prefactor also occurs in the denominator of the second
coefficient, so substituting a zero before resolving cancellations is invalid.
This provides a concrete comparison task: match the operators and measures,
track each arithmetic argument and cancellation, then test the resulting
boundary conditions and residuals. It does not yet supply the desired
zero-to-spectrum implication.

## Recommended extensions

1. Formalize the Mellin half-density transform and the windowed feature
   identity; connect them to [FeatureRKHS.lean](FeatureRKHS.lean).
2. Formalize the signed radial expression and shifted positive Casimir,
   including domain and measure. Reuse the abstract resolvent results where
   their hypotheses can be supplied. The elementary spectral-parameter
   implication is already proved in
   [SpectralParameter.lean:49](/Users/socrates/projects/physics/fpl/v2/selberg-zeta/SelbergZeta/SpectralParameter.lean:49)
   in the equivalent normalization \(s(1-s)\).
3. Transport the finite counting remainder through the exact Mellin/Fourier
   realization. For geometric modes, first prove a quantitative comparison
   of their Gram kernels and remainders.
4. Investigate the actual arithmetic spectral transform. A positive-density
   lower bound on the remainder is a smaller contribution to Lamzouri's
   result than a complete zero-spectrum theorem.

The strongest immediate contribution is the exact analytic bridge and formal
preservation of the counting information. The manuscript provides a specific
geometric operator for further work, while explicitly leaving the decisive
zero-spectrum identification open.
