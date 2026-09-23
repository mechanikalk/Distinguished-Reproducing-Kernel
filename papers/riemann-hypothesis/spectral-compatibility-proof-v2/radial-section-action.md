# The Section Operator On The Actual Radial Root Response

## Result And Scope

This calculation evaluates the existing section operator, not a new root action.
For \(0<\operatorname{Re}s<1\), put \(\lambda=4s(s-1)\). The radial response
already constructed in KernelRootConstruction.lean has the analytic readings
\[
 \phi_{\varepsilon,s}(z)
 =F_s\!\left(\frac{\varepsilon\|z\|^2}{1+\varepsilon\|z\|^2}\right).
\]
With the exact signed section measures in the current DRK manuscript,
\[
 \boxed{P_-\phi_{-,s}=C_-(s)\,\mathbf1,\qquad
 C_-(s)=\frac{\Gamma(1+2s)\Gamma(3-2s)}2,}
 \tag{1}
\]
\[
 \boxed{P_+\phi_{+,s}=C_+(s)\,\mathbf1,\qquad
 C_+(s)=\frac{720}{\Gamma(4+2s)\Gamma(6-2s)}.}
 \tag{2}
\]
The right sides have constant section coefficients in the anchored affine
frame, not the form \(C_\varepsilon(s)\phi_{\varepsilon,s}\).
On CP2, \(\mathbf1\) denotes that section coefficient, not a claim that the
line-bundle section is a globally constant scalar function.
The domain restriction ensures convergence of the actual integrals;
these are not assignments by analytic regularization.

The calculation concerns the section component \(P_\varepsilon\) of the
explicit section-state candidate. It does not identify that candidate as the
complete DRK operator or substitute it for the manuscript's distinct
normalized-overlap operator \(M_\varepsilon\).

## 1. Start With The Existing Recurrence

The source defines \(F_s(y)=\sum_{n\ge0}f_n(s)y^n\) by
\[
 f_0=1,\qquad
 f_{n+1}=\frac{n(n+2)-\lambda}{(n+1)(n+2)}f_n.
 \tag{3}
\]
It solves
\[
 -[y(1-y)F_s''+(2-3y)F_s']=\lambda F_s,\qquad F_s(0)=1.
 \tag{4}
\]
Set
\[
 a=2-2s,\qquad b=2s,\qquad a+b=2,\qquad ab=-\lambda.
\]
Then \(n(n+2)-\lambda=(n+a)(n+b)\), so induction gives
\[
 f_n=\frac{(a)_n(b)_n}{(2)_n\,n!}.
 \tag{5}
\]
The customary name for this already specified solution is
\[
 F_s(y)={}_2F_1(a,b;2;y).
 \tag{6}
\]
No new spectral parameter or eigenvalue has been introduced.

On CP2, \(y=x/(1+x)\in[0,1)\), so (5) converges throughout the affine
radial chart. On CH2, \(y=-x/(1-x)\) leaves the unit disk when \(x>1/2\).
One must not insert the formal series (5) term by term over the whole ball.

A convergent reading on the full CH2 radial interval is instead
\[
 \phi_{-,s}(x)
 =(1-x)^a\,{}_2F_1(a,a;2;x),\qquad 0\le x<1.
 \tag{7}
\]
This is the Pfaff identity for (6). It agrees with the original germ near
zero and extends it along the negative real \(y\)-axis. Powers of positive
real numbers use the real logarithm.
[Transformation identity: DLMF 15.8.1](https://dlmf.nist.gov/15.8.E1).

## 2. Insert The Kernel And Its Measure

The existing operator is
\[
 (P_\varepsilon f)(z)=\int K_\varepsilon(z,w)f(w)\,d\mu_\varepsilon(w),
 \qquad
 K_\varepsilon(z,w)=(1+\varepsilon\langle z,w\rangle)^{3\varepsilon}.
 \tag{8}
\]
Here
\[
 d\mu_-=\frac2{\pi^2}dV\quad(\|w\|<1),\qquad
 d\mu_+=\frac{20}{\pi^2}(1+\|w\|^2)^{-6}dV\quad(w\in\mathbb C^2).
 \tag{9}
\]
These are section measures, including the relevant fiber metric,
not invariant scalar volume measures.

Write \(w=\sqrt{x}\xi\), with normalized angular measure \(d\sigma\) on
\(S^3\). Since \(dV=\pi^2x\,dx\,d\sigma\), the radial parts are
\[
 2x\,dx\quad(0\le x<1),\qquad
 \frac{20x}{(1+x)^6}\,dx\quad(0\le x<\infty).
 \tag{10}
\]

## 3. The Angular Integral Selects The Constant Kernel Term

For every positive integer \(m\), rotation \(\xi\mapsto e^{i\theta}\xi\)
preserves \(d\sigma\) and gives
\[
 I_m:=\int_{S^3}\langle z,\xi\rangle^m\,d\sigma
 =e^{-im\theta}I_m.
\]
Choose a phase with \(e^{-im\theta}\ne1\); then \(I_m=0\). Also \(I_0=1\).
Therefore
\[
 \int_{S^3}K_\varepsilon(z,\sqrt{x}\xi)\,d\sigma(\xi)=1.
 \tag{11}
\]
For the noncompact kernel, its power expansion is uniformly absolutely
convergent in the angular variable for fixed interior \(z\), uniformly
over \(0\le x<1\), since \(|\langle z,w\rangle|\le\|z\|<1\).
The compact expansion is finite.

A radial input has no angular phase to pair with the nonconstant kernel
terms. For every radial input in the section \(L^2\) space, (8) reduces to
\[
 \boxed{(P_-f)(z)=2\int_0^1 x f(x)\,dx,}
 \qquad
 \boxed{(P_+f)(z)=20\int_0^\infty\frac{x f(x)}{(1+x)^6}\,dx.}
 \tag{12}
\]
Absolute convergence of the original pointwise kernel integral follows
from Cauchy-Schwarz with its kernel section.

Unlike a holomorphic monomial, a power of the radial variable supplies no
opposite angular factor. This is why the coefficientwise reproduction
calculation does not describe this input.

## 4. Convergence For The Actual Root Response

In the open strip, both \(\operatorname{Re}a\) and \(\operatorname{Re}b\)
lie between zero and two. Euler's representation gives
\[
 F_s(-R)=\frac1{\Gamma(b)\Gamma(a)}
 \int_0^1 t^{b-1}(1-t)^{a-1}(1+Rt)^{-a}\,dt,\qquad R\ge0.
 \tag{13}
\]
Because \(|(1+Rt)^{-a}|\le1\), the absolute value is bounded independently
of \(R\). Thus \(\phi_{-,s}\in L^2(\mu_-)\).
[Integral representation: DLMF 15.6.1](https://dlmf.nist.gov/15.6.E1).

For the compact reading, \(a+b=2\) gives
\[
 F_s(y)=O_s(1+|\log(1-y)|)\quad(y\uparrow1).
\]
The section measure in \(y=x/(1+x)\) is \(20y(1-y)^3\,dy\),
so \(\phi_{+,s}\in L^2(\mu_+)\) as well.
[Endpoint behavior: DLMF 15.4.21](https://dlmf.nist.gov/15.4.E21).

These are measurable radial section coefficients in the specified affine
frame. Ambient \(L^2\) membership does not make them holomorphic sections.

## 5. Evaluate The Noncompact Integral

Use (7) in (12):
\[
 C_-(s)=2\int_0^1x(1-x)^a\,{}_2F_1(a,a;2;x)\,dx.
\]
Integrating the convergent expansion gives
\[
 \begin{aligned}
 C_-(s)
 &=2\sum_{n=0}^\infty
 \frac{(a)_n^2}{(2)_n n!}\,\mathrm B(n+2,a+1)\\
 &=2\,\mathrm B(2,a+1)\,{}_2F_1(a,a;a+3;1).
 \end{aligned}
 \tag{14}
\]
The integral of the absolute value of each term is
\(O_s(n^{\operatorname{Re}a-4})\). Since \(\operatorname{Re}a<2\), the
absolute sum converges, justifying this interchange.

With \(\operatorname{Re}(3-a)>0\), the value at one is
\[
 {}_2F_1(a,a;a+3;1)
 =\frac{\Gamma(a+3)\Gamma(3-a)}{\Gamma(3)^2}.
\]
Combining with
\(\mathrm B(2,a+1)=\Gamma(a+1)/\Gamma(a+3)\) gives
\[
 C_-(s)=\frac{\Gamma(a+1)\Gamma(3-a)}2
       =\frac{\Gamma(3-2s)\Gamma(1+2s)}2.
 \tag{15}
\]
[Value at one: DLMF 15.4.20](https://dlmf.nist.gov/15.4.E20).

No divergent individual powers of \(y=-x/(1-x)\) were integrated.
The convergent representation (7) is essential.
Indeed \(\int_0^1 2x|y_-(x)|^n\,dx=\infty\) for every integer \(n\ge1\),
even though the complete continued response in (13) is bounded.

## 6. Evaluate The Compact Integral

Substitute \(y=x/(1+x)\) in (12):
\[
 C_+(s)=20\int_0^1y(1-y)^3\,{}_2F_1(a,b;2;y)\,dy.
\]
The integrated coefficients are
\[
 20\,\mathrm B(n+2,4)=
 \frac{120}{(n+2)(n+3)(n+4)(n+5)}
 =\frac{(2)_n}{(6)_n}.
 \tag{16}
\]
Hence
\[
 C_+(s)=\sum_{n=0}^\infty\frac{(a)_n(b)_n}{(6)_n n!}
       ={}_2F_1(a,b;6;1).
\]
The original coefficients are \(O_s(n^{-1})\), so the integrated absolute
terms are \(O_s(n^{-5})\), justifying interchange.
Since \(6-a-b=4\), the same value-at-one identity gives
\[
 C_+(s)=\frac{\Gamma(6)\Gamma(4)}{\Gamma(6-a)\Gamma(6-b)}
       =\frac{720}{\Gamma(4+2s)\Gamma(6-2s)}.
 \tag{17}
\]

Whenever termwise integration is justified, the actual radial coefficient
operation is therefore
\[
 (P_+^{\rm radial}f)_0
 =\sum_{n\ge0}\frac{120 f_n}{(n+2)(n+3)(n+4)(n+5)},\qquad
 (P_+^{\rm radial}f)_m=0\quad(m\ge1).
 \tag{18}
\]
It is a weighted scalar functional, not the coefficientwise identity.

## 7. The Joint Casimir Check

Gamma recurrence cancels the Gamma factors from the product:
\[
 C_-(s)C_+(s)
 =\frac{360}{
 (1+2s)(2+2s)(3+2s)(3-2s)(4-2s)(5-2s)}.
\]
The paired factors satisfy
\[
 (1+2s)(3-2s)=3-\lambda,\quad
 (2+2s)(4-2s)=8-\lambda,\quad
 (3+2s)(5-2s)=15-\lambda.
\]
Thus
\[
 \boxed{C_-(s)C_+(s)=
 \frac{360}{(3-\lambda)(8-\lambda)(15-\lambda)}.}
 \tag{19}
\]
This is compatibility with the same Casimir coordinate on both readings.
It is a product of scalar averages, not a proved composition of a dual map
and its inverse.
The three offsets are the values \(\ell(\ell+2)\) at \(\ell=1,2,3\).

All Gamma arguments in (15) and (17) have positive real part in the strip.
Both averages are finite, nonzero, and symmetric under \(s\mapsto1-s\).
Neither singles out arithmetic zeros or imposes the critical line.

## 8. Checks And Consequences

At \(s=1/2\),
\[
 F_{1/2}(y)=-\frac{\log(1-y)}{y},\qquad
 C_-(1/2)=\frac12,\qquad C_+(1/2)=\frac54.
 \tag{20}
\]
The limiting values \(s=0,1\) give the constant response and both averages one.
These are parameter checks, not assertions that test parameters are zeta zeros.

For every parameter in the open strip,
\(F_s'(0)=-\lambda/2\ne0\), whereas the output (12) has derivative zero.
Thus this section operator does not reproduce the nonconstant radial
response on either branch. This does not contradict reproduction of its own
holomorphic section space.

For the explicit section-state presentation, the result is
\[
 T_{K_\varepsilon}^{\rm sec}(\Sigma_{\phi_{\varepsilon,s}})
 =\bigl(K_\varepsilon,\Sigma_{C_\varepsilon(s)\mathbf1}\bigr).
 \tag{21}
\]
The maintained kernel component still reproduces exactly. The radial input
component is projected to a constant, which the next section update fixes.

The formal identity in RootScalarClosure.lean therefore cannot be used as
this radial integral evaluation: its angular pairing is different.
This derivation neither obtains \(b^{1-2\operatorname{Re}s}\) nor supplies
the earlier scaled-response return premise.

## Verification

The script check_radial_section_action.py compares numerical quadrature
of the radial integrals with (15) and (17), checks the source recurrence,
tests the angular kernel average off the origin, and verifies (19).
It requires mpmath==1.3.0; numerical agreement is not a proof of convergence.

RadialSectionChecks.lean checks the angular Fourier selection, the finite
compact phase average, and the polynomial Casimir factorization.
The full C2 integral reduction and Gamma evaluations above are mathematical
derivations, not yet Lean theorems. No analytic identity is added as an axiom.

The focused Lean file passed with warnings treated as errors and only the
standard propext, Classical.choice, and Quot.sound dependencies. At 60-digit
working precision, all five numerical parameter checks passed, including
an on-line parameter with imaginary part six and two off-line parameters.
The largest relative error in the displayed radial quadrature comparisons
was below \(4.2\times10^{-55}\). The separate finite angular sampling test
passed its stated \(10^{-25}\) tolerance.

The existing source operators and the two prior checkpoint commits are unchanged.
