# Exact Reproduction Of The Signed Compact-Dual Kernel

## Correction To The Previous Calculation

The manuscript's realized kernel is the single signed compact-dual expression

\[
K_\varepsilon(z,w)=(1+\varepsilon\langle z,w\rangle)^{3\varepsilon},
\qquad \varepsilon\in\{-1,+1\}.
\tag{1}
\]

The signs specify its CH2 and CP2 evaluations, not independently chosen
kernels. This expression appears in `eq:kernel` of
[main-grassroots-drk-spectral-closure.tex](../tex/main-grassroots-drk-spectral-closure.tex)
and in the signed-power formula of the compact-dual invariant calculus.

The preceding calculation used the minus evaluation in an archived integral
with a different weight. It did not use the exact reproducing measures stated
immediately after (1) in the current manuscript. Its reported mismatch and
proposed inverse correction are therefore not defects or required corrections
of this kernel's reproduction law. That interpretation is withdrawn.

## The Actual Reproducing Measures

In the manuscript's affine convention, with ordinary Lebesgue measure on C2,

\[
d\mu_-(\zeta)=\frac2{\pi^2}dV(\zeta),\qquad \|\zeta\|<1,
\]
\[
d\mu_+(\zeta)=\frac{20}{\pi^2}
 \frac{dV(\zeta)}{(1+\|\zeta\|^2)^6},\qquad \zeta\in\mathbb C^2.
\tag{2}
\]

The compact formula includes the section metric in the affine chart. Its
holomorphic section space is represented by polynomials of total degree at
most three; the noncompact holomorphic reproducing space has all nonnegative
degrees. Reproduction is not a claim that the integral fixes arbitrary
nonholomorphic functions.

Put \(x=\|\zeta\|^2\), \(u=\langle z,w\rangle\), and normalize the angular
measure \(d\sigma\) on \(S^3\) to one. Since
\(dV=\pi^2x\,dx\,d\sigma\), the radial measures in (2) are

\[
2x\,dx\quad(0\le x<1),\qquad
\frac{20x}{(1+x)^6}\,dx\quad(0\le x<\infty).
\tag{3}
\]

In particular, the noncompact reproducing measure is not the divergent radial
metric-volume weight \(x(1-x)^{-3}dx\) used in the earlier test.

## Direct Coefficient Calculation

For both evaluations the angular contraction is

\[
\int_{S^3}\langle z,\xi\rangle^m\langle\xi,w\rangle^n\,d\sigma
=\delta_{mn}\frac{u^m}{m+1}.
\tag{4}
\]

Write \(K_\varepsilon(z,w)=\sum_m a_{\varepsilon,m}u^m\). The coefficient
returned by composition with (2) is therefore

\[
\frac{a_{\varepsilon,m}^2}{m+1}M_{\varepsilon,m},
\tag{5}
\]

where \(M_{\varepsilon,m}\) is the radial moment in (3).

For the noncompact evaluation,

\[
a_{-,m}=\frac{(m+1)(m+2)}2,\qquad
M_{-,m}=2\int_0^1 x^{m+1}dx=\frac2{m+2}.
\]

Consequently,

\[
\boxed{\frac{a_{-,m}^2}{m+1}\frac2{m+2}=a_{-,m}\quad(m\ge0).}
\tag{6}
\]

The previously proposed multiplier \(2/(m+2)\) is already supplied by the
correct radial measure. It is not an extra operator to introduce.
For example, the first-degree return is \((9/2)(2/3)=3\), not \(9/2\).

For the compact evaluation, \(a_{+,m}=\binom3m\) for \(0\le m\le3\).
The substitution \(t=x/(1+x)\) gives

\[
M_{+,m}=20\int_0^\infty\frac{x^{m+1}}{(1+x)^6}dx
=20\int_0^1t^{m+1}(1-t)^{3-m}dt
=\frac{(m+1)!(3-m)!}{6}
=\frac{m+1}{a_{+,m}}.
\]

Thus

\[
\boxed{\frac{a_{+,m}^2}{m+1}M_{+,m}=a_{+,m}\quad(0\le m\le3).}
\tag{7}
\]

The noncompact expansion converges in the reproducing norm for each interior
endpoint: its squared coefficient sum is \(K_-(z,z)<\infty\). This justifies
the inner-product computation by limits of finite expansions. The compact
expansion is finite. Equations (6) and (7) give

\[
\boxed{\int K_\varepsilon(z,\zeta)K_\varepsilon(\zeta,w)
 d\mu_\varepsilon(\zeta)=K_\varepsilon(z,w).}
\tag{8}
\]

This returns the kernel with coefficient one on both evaluations. There is no
boundary cutoff or subsequent scalar correction in (8).

## Where The Previous Integral Changed The Problem

For the normalized overlap,

\[
\widehat K_\varepsilon(z,w)=
\frac{K_\varepsilon(z,w)}{\sqrt{K_\varepsilon(z,z)K_\varepsilon(w,w)}},
\]

equation (8) equivalently reads

\[
\int\widehat K_\varepsilon(z,\zeta)\widehat K_\varepsilon(\zeta,w)
 K_\varepsilon(\zeta,\zeta)d\mu_\varepsilon(\zeta)
=\widehat K_\varepsilon(z,w).
\tag{9}
\]

Up to the fixed global metric normalization,
\(K_\varepsilon(\zeta,\zeta)d\mu_\varepsilon(\zeta)\) is the invariant
metric volume. The earlier test instead used
\(K_\varepsilon(\zeta,\zeta)dV_{g_\varepsilon}(\zeta)\) here. It introduced
an extra diagonal kernel weight. That explains the divergent cutoff and its
changed coefficient moments.

The radial-insertion limits calculated for that different weight also cannot
be carried over as properties of (8) or of the full pair-valued DRK closure.
The complete produced-state action is a separate calculation; (8) establishes
kernel reproduction and does not identify an arbitrary radial germ with a
holomorphic reproducing section.

## Computed First Return And Recursion

The reduced composition is now an explicit Lean operator on the kernel's
coefficient sequence:

\[
\mathcal C_\varepsilon(a)_m
=a_m^2\,\operatorname{angularMoment}(m)\,M_{\varepsilon,m}.
\]

`noncompactMomentClosure` uses every nonnegative degree, and
`compactMomentClosure` uses the four compact degrees. Equations (6) and (7)
prove their first return at the DRK coefficients directly. Iteration then gives

\[
\mathcal C_\varepsilon^{\,n}(a_\varepsilon)=a_\varepsilon
\qquad(n\ge0).
\]

The first return is a proved calculation, not an input certificate. Each
iteration uses the previous output as its input. The finite compact sum and
the convergent noncompact series reconstruct the signed kernel after every
nonempty number of passes. Regression examples also check that a degree-zero
input of two returns four, then sixteen: the implementation does not reset
arbitrary coefficients to the DRK value.

This closes the reduced kernel-composition recursion. It does not identify
the separately defined quadratic arithmetic packet action with that
composition. In `RootScalarClosure.lean`, the computed compact return is
linked to the unscaled root germ's normalization without an `ExactClosedState`
input; its difference from the quadratic response is still the calculated
residual minus one. No rootwise coefficient equality is assumed or inferred
from regeneration alone.

## Verification

The active file [ExactKernelReproduction.lean](ExactKernelReproduction.lean)
now proves:

- `signedKernel_plus` and `signedKernel_minus`: the earlier affine formulas
  are the two evaluations of the one signed expression (1).
- `angular_moment` and `noncompact_radial_moment`: the actual interval
  integrals supplying the factors in (4) and (6), for every nonnegative degree.
- `compact_radial_moment`: the actual improper integrals in (7), including
  their evaluation from explicit primitives and limits at infinity. Neither
  moment values nor integrability are introduced as hypotheses.
- `noncompact_reproducing_coefficient` and `compact_reproducing_coefficient`:
  coefficient equality using those actual integral factors.
- `noncompact_reduced_reproduction`: the complete noncompact expansion
  converges to `signedKernel (-1)` as a `HasSum` theorem.
- `compact_reduced_reproduction`: the full finite compact expansion equals
  `signedKernel 1`.

The new file passed with warnings treated as errors. All printed theorem
dependencies are `propext`, `Classical.choice`, and `Quot.sound`, with no added
axioms or unfinished proofs. Independent rational checks also passed for
noncompact degrees 0 through 30 and all four compact degrees; the Lean
noncompact results are for all degrees, not limited to that test range.

The formal reconstruction is the angularly reduced version of (8). The polar
measure decomposition and spherical orthogonality identifying that expression
with the full C2 integral are derived above but have not been formalized in
Lean. No full pair-valued root-packet closure is claimed by these lemmas.

The earlier cutoff note and `archive/ClosureIntegral.lean` are retained only
as calculations of a different archived expression. That Lean file is not
imported or run by the active proof. No source manuscript or RH theorem has
been changed.
