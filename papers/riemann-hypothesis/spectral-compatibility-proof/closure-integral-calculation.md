# Archived Weighted-Integral Calculation

## Correction: Not The Current Kernel Reproduction Law

The interpretation of this calculation as a mismatch in DRK reproduction is
withdrawn. The current manuscript specifies
`K_eps(z,w) = (1 + eps <z,w>)^(3 eps)` with exact reproducing measures that
differ from the metric-volume weight used below. With those measures, both
evaluations reproduce with coefficient one. The factor `2/(m+2)` proposed
below as a correction is already present as the noncompact radial moment.

See [exact-kernel-reproduction.md](exact-kernel-reproduction.md) for the
correct calculation. The cutoff identities below remain identities for the
archived expression, but their kernel mismatch and radial-insertion limits
are not conclusions about the current DRK reproduction law or its full
pair-valued action.

## What Is Being Evaluated

This calculation uses the actual integral in the archived original DRK manuscript,
[no-free-parameters.tex](../../no-free-parameters/archive/2026-07-14-canonical-hybrid-cleanup/tex/no-free-parameters.tex),
in the section immediately preceding "First Variation of the Closure Ratio":

\[
T_K(z,w)=\int \widehat\Phi(z,\zeta)\widehat\Phi(\zeta,w)
 K(\zeta,\zeta)\,dV_g(\zeta),\qquad
\widehat\Phi(z,w)=\frac{K(z,w)}{\sqrt{K(z,z)K(w,w)}}.
\]

We calculate its undeformed CH2 branch, its leading scalar cutoff normalization,
and a scalar radial-response insertion. The original passage labels its analysis
perturbative and does not specify the full regularized action on an arbitrary
produced state. The current original manuscript defines that action as a
pair-valued closure event. These distinctions matter: the insertion below is
explicitly defined here, not asserted to be that full pair-valued action.

## 1. The Kernel And Its Measure

Write

\[
K(z,w)=(1-\langle z,w\rangle)^{-3},\quad x=\|\zeta\|^2,
\quad u=\langle z,w\rangle,\quad
D(z,w)=[K(z,z)K(w,w)]^{-1/2}.
\]

For \(g=\partial\bar\partial\log K(z,z)\),

\[
g_{i\bar j}=3\left(\frac{\delta_{ij}}{1-x}
 +\frac{\bar z_i z_j}{(1-x)^2}\right),\qquad
\det g=9(1-x)^{-3}.
\]

After the angular measure is normalized to total mass one, the radial volume
is a constant times \(w(x)\,dx\), where

\[
w(x)=\frac{x}{(1-x)^3}.
\]

All global volume constants cancel in the normalized return. The two diagonal
overlaps cancel the explicitly inserted \(K(\zeta,\zeta)\), so the cutoff is

\[
T_\eta K(z,w)=D(z,w)\int_0^{1-\eta}w(x)
 \int_{S^3}K(z,\sqrt{x}\xi)K(\sqrt{x}\xi,w)\,d\sigma(\xi)\,dx.
\tag{1}
\]

Here \(0<\eta<1\) is the cutoff, not the compact/noncompact sign. The origin
fixes a scalar normalization:

\[
N_\eta=T_\eta K(0,0)=\int_0^{1-\eta}w(x)\,dx
=\frac{(1-\eta)^2}{2\eta^2}.
\tag{2}
\]

The primitive is \(x^2/[2(1-x)^2]\). Any scalar normalization with unit return
at the origin is asymptotic to \(N_\eta\).

## 2. The Full Kernel Return

The kernel coefficients and angular contraction are

\[
a_m=\binom{m+2}{2}=\frac{(m+1)(m+2)}2,\qquad
\int_{S^3}\langle z,\xi\rangle^m\langle\xi,w\rangle^n d\sigma
=\delta_{mn}\frac{u^m}{m+1}.
\]

The phase action eliminates unequal degrees. For equal degrees, unitary
invariance and polarization reduce the coefficient to
\(\int |\xi_1|^{2m}d\sigma=\int_0^1 t^m dt=1/(m+1)\).
Substitution into (1) gives

\[
\frac{T_\eta K(z,w)}{N_\eta}
=D(z,w)\sum_{m=0}^\infty\frac{a_m^2}{m+1}\mu_m(\eta)u^m,
\quad
\mu_m(\eta)=\frac1{N_\eta}\int_0^{1-\eta}
 \frac{x^{m+1}}{(1-x)^3}\,dx.
\tag{3}
\]

For each fixed \(m\), \(\mu_m\to1\): the normalized radial measure concentrates
at \(x=1\). Also \(0\le\mu_m\le1\). Since \(|u|<1\), a summable polynomial
times \(|u|^m\) bounds the series and justifies passing the limit through it.
Thus

\[
\boxed{\lim_{\eta\downarrow0}\frac{T_\eta K(z,w)}{N_\eta}
=D(z,w)\frac{1+u/2}{(1-u)^4}.}
\tag{4}
\]

Even compared with the normalized input \(\widehat\Phi=D(1-u)^{-3}\),
the return ratio is

\[
\frac{\text{return}}{\widehat\Phi}=\frac{1+u/2}{1-u}.
\tag{5}
\]

It is not constant. The first two analytic coefficients are \(1,9/2\),
where the kernel has \(1,3\). A scalar correction preserving the first
coefficient cannot repair the second. Comparison with the raw kernel additionally
retains the factor \(D\), so it does not remedy the mismatch.

This is a result about the displayed integral with a scalar normalizer.
The archived discussion's endpoint-dependent "scalar boundary obstruction"
must not be mistaken for one constant multiplying the whole kernel.

### A Kernel-Determined Correction

There is an explicit degreewise correction. On the analytic factor, set
\(\mathcal E=u\partial_u\). Then

\[
\frac{\mathcal E+2}{2}(1-u)^{-3}
=\frac{1+u/2}{(1-u)^4},\qquad
Q^{-1}(u^m)=\frac{2}{m+2}u^m.
\tag{6}
\]

Equivalently,
\(Q^{-1}h(u)=2\int_0^1 t\,h(tu)\,dt\).
This restores the kernel at the boundary-residue level without a fitted
parameter. It acts on the analytic factor before restoring \(D\).
It is not a single scalar normalization, and it must be justified as part
of the kernel-generated operator, not applied after declaring an event exact.
The homogeneous holomorphic degree \(m\) has not been identified with a
radial Casimir label \(\nu\); substituting \(m=2s-2\) would be an additional,
unproved step. Equation (6) alone makes no such substitution.

## 3. Insert The Actual Scalar Radial Response

The RH manuscript's `eq:germ` and arithmetic label \(\nu=2s-2\) give

\[
F_s(x)=\Phi_{-,2s-2}(x)
={}_2F_1(2-2s,2s;2;-x/(1-x)),\qquad F_s(0)=1.
\]

Define a scalar insertion into (1), evaluated at the origin:

\[
A_\eta(s)=\frac1{N_\eta}\int_0^{1-\eta}w(x)F_s(x)\,dx.
\tag{7}
\]

No arithmetic zero or critical-line restriction has been used. The inherited
radial equation and its divergence form are

\[
\mathcal C_-F_s=\lambda_sF_s,\quad \lambda_s=4s(s-1),\quad
\mathcal C_-=x(1-x)^2\partial_x^2+(1-x)(2-x)\partial_x,
\]
\[
w\mathcal C_-F=(pF')',\qquad p(x)=\frac{x^2}{1-x},\quad
p'(x)=\frac{x(2-x)}{(1-x)^2}.
\tag{8}
\]

Since \(F_s\) is analytic at the origin, \(pF_s'\to0\) there. Integration
of (8) and division by (2) yield the exact finite-cutoff formula

\[
\boxed{A_\eta(s)=\frac{2\eta}{4s(s-1)}F_s'(1-\eta),\quad s\ne0,1.}
\tag{9}
\]

For nonreal \(s\), the hypergeometric connection formulas give

\[
F_s(1-\eta)=
\frac{\Gamma(4s-2)}{\Gamma(2s)^2}\eta^{2-2s}(1+O(\eta))
+\frac{\Gamma(2-4s)}{\Gamma(2-2s)^2}\eta^{2s}(1+O(\eta)).
\tag{10}
\]

This follows by applying the Pfaff transformation to obtain
\((1-x)^{2-2s}{}_2F_1(2-2s,2-2s;2;x)\), then the connection at \(x=1\).
The two analytic correction factors also justify differentiating the expansion.
Nonreal \(s\) avoids the resonant integer exponent differences.
Powers use the real logarithm of positive \(\eta\).
See [NIST DLMF 15.8.1 and 15.8.4](https://dlmf.nist.gov/15.8).

Both exponents have positive real part when \(0<\Re s<1\).
Consequently (9) gives

\[
\boxed{\lim_{\eta\downarrow0}A_\eta(s)=0
\quad(0<\Re s<1,\ \Im s\ne0).}
\tag{11}
\]

The exceptional real center is also explicit:
\(F_{1/2}(x)=-(1-x)\log(1-x)/x\), continuously extended at zero, and

\[
A_\eta(1/2)=\frac{2\eta(-\log\eta-1+\eta)}{(1-\eta)^2}\longrightarrow0.
\]

Thus the leading scalar insertion does not distinguish on-line from off-line
nonreal parameters. This is not a claim that a full arithmetic root packet is
annihilated: its reciprocal components and any retained subleading residues
are not the scalar operation (7).

In fact, the insertion \(1+F_s\) has normalized origin return \(1+A_\eta(s)\to1\)
throughout the strip. A vanishing contribution to the maintained kernel channel
can therefore be consistent with a unit kernel return in a larger state.
This is why the original DRK's separate produced-state component cannot be
replaced by the scalar calculation. No such replacement is made here.

## 4. Consequence For The Remaining Lean Input

The earlier algebraic calculation proves

\[
\mathcal R_b(s)=\frac{|b^{-s}|^2}{b^{-1}}=b^{1-2\Re s},\qquad
\mathcal R_b(s)=1\ \Longleftrightarrow\ \Re s=\tfrac12
\quad(b>0,\ b\ne1).
\]

Equations (4) and (11) do not identify this residual with a unit kernel-return
coefficient at an arithmetic root. In particular, no denominator norm \(b\)
occurs in the scalar insertion until its action has been specified.

The RH manuscript's full packet includes \(e_\rho,e_{1-\bar\rho},d_\rho\),
and its determinant-one matrix is not the scalar function \(F_\rho\).
To calculate its exact closure, the regularized operator must specify how
these components enter the integral, which boundary coefficients survive,
and how their pairing yields the returned kernel. The assertion
\(T_K(\mathscr P_\rho)=(K,\mathscr P_\rho)\) does not itself provide that
substitution rule. The scalar test is therefore not a calculation of that
entire event and cannot discharge the arithmetic-root closure input.

## Verification

- `archive/ClosureIntegral.lean` checks the actual cutoff mass integral, the flux
  derivative, the weighted radial two-jet identity, the boundary normalization
  algebra, and the kernel coefficient mismatch and inverse multiplier.
- The legacy three-file Lean check passed before this test was archived,
  with warnings treated as errors. The active check now replaces this file
  with `ExactKernelReproduction.lean`.
  Printed theorem dependencies are only `propext`, `Classical.choice`, and
  `Quot.sound`; there are no added axioms or unfinished proofs.
- Angular integration, convergence of the kernel series, the Green identity
  for the hypergeometric germ, and its boundary expansion are derived above;
  they are not claimed as formalized Lean results.
- `check_closure_integral.py` independently compares quadrature with (9) at
  \(s=1/2+i\) and \(s=3/4+i\), checks (10), and verifies (5) at \(u=1/4\).
  Neither test parameter is asserted to be an arithmetic zero.
- At 45-digit precision, the maximum quadrature/Green relative discrepancy
  was below \(1.4\times10^{-46}\). At cutoffs \(10^{-2},10^{-3},10^{-4}\),
  the kernel return ratios were approximately 1.45955, 1.49571, 1.49957,
  approaching the exact limit 1.5. Numerical checks supplement, not replace,
  the derivations.

The source manuscripts and the existing conditional RH endpoints are unchanged.
