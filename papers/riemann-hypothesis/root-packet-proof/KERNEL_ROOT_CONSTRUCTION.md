# Kernel-Generated Root Responses: Construction and Exact Return

## Scope: The Original Arithmetic Construction Is Retained

The calculations below test particular scalar response candidates. They do
not replace the original arithmetic root construction, and their failure to
supply the desired native Casimir diagonal does not invalidate that original
construction.

The compact-dual monograph uses the original kernel operator's characteristic
determinant, not the boundary functions below. Its Chapter 5, "Canonical
compact-dual kernel realization", specifies

\[
 \widehat Z(s)=E(s)\det\bigl(I-(s(1-s)-\lambda_0)R_K(\lambda_0)\bigr),
 \qquad R_K(\lambda_0)=(T_K-\lambda_0 I)^{-1},\quad E(s)\ne0.
\]

Under that identification and its stated Fredholm setting, an arithmetic
zero `rho` yields a nonzero vector `u` in the kernel of the displayed
resolvent pencil. Write `a=rho(1-rho)-lambda0`. Since the pencil is the
identity at `a=0`, a zero has `a!=0`. Its equation is `u=a R_K u`, so
`u` belongs to the domain of `T_K` and

\[
 T_Ku=\rho(1-\rho)u.
\]

That is the source's native-operator route. Its eigenvalue is `-1/4` times
the later Casimir parameter `4rho(rho-1)`; this scalar relation must not be
mistaken for a proved identification of two independently defined operators.
Checking the original determinant identity and the actual operator/pairing
construction remains distinct from testing a replacement scalar function.

The downstream Hilbert-space resolvent calculation is now checked in
`lean/NativeResolventRoot.lean`. It derives a nonzero domain eigenvector
`v=R_K u` and its norm and diagonal, from compactness, the right-resolvent
identity, and pencil singularity. Its analytic premises are explicit;
it does not claim to formalize the source determinant identity. This file's
scalar candidates are not dependencies of that resolvent route. The companion's
`AlgebraicClosure.lean` does reuse the full formal radial series as its canonical
arithmetic readout; `RootPacket.lean` now imports that construction. This reuse
does not identify the series with its compact integral return or assert native
pair-valued closure.

The later `../tex/main-arithmetic-root-representation.tex`, section "One
complete arithmetic root representation", also constructs all arithmetic
eigenvectors and the exact normalized characteristic determinant. Its
reference Hilbert norm is explicitly not declared to be the native compact
norm. Those arithmetic results remain in use.

This calculation starts with the realized DRK kernel and the scalar Casimir
used in the manuscript. It does not assign eigenvalues to abstract root
labels. It constructs responses at **every** complex parameter and then
specializes to an arithmetic root. The calculation distinguishes the
reproducing integral `P_K` from the pair-valued event `T_K(Sigma)=(K,Sigma')`;
no equality between these different operations is assumed.

## 1. Construction Directly From K

Use the negative reading and its stated reproducing measure:

\[
 K_-(z,w)=(1-z\cdot\bar w)^{-3},\qquad
 d\mu_-(w)=2\pi^{-2}dV(w),\qquad z,w\in\mathbb B^2.
\]

Fix a unit boundary direction `omega`. The normalized kernel limit gives

\[
 p_\omega(z)=\lim_{a\uparrow1}
 \frac{|K_-(z,a\omega)|^{2/3}}{K_-(z,z)^{1/3}}
 =\frac{1-|z|^2}{|1-z\cdot\bar\omega|^2},\qquad B_\omega=\log p_\omega.
\]

The **unaveraged** response is

\[
 f_{s,\omega}(z)=\exp(2s B_\omega(z)).
\]

There is no branch ambiguity: `p` is positive and `B` is real. It satisfies
`f(0)=1`, so it is nonzero. A root `rho` gives `f_(rho,omega)` by substitution;
the formula itself does not select arithmetic zeros.

In the manuscript's fixed normalization the kernel metric gives

\[
 C_-=(1-|z|^2)\sum_{i,j}(\delta_{ij}-z_i\bar z_j)
                   \partial_{z_i}\partial_{\bar z_j}.
\]

Direct differentiation gives `C_- B = -2` and the metric contraction
`(dB,dB) = 1`. Consequently,

\[
 \boxed{C_-f_{s,\omega}=(4s^2-4s)f_{s,\omega}.}
\]

This is the Casimir response calculated on the kernel-generated function,
not an eigenvalue inserted into a root-indexed diagonal matrix. The detailed
metric contractions are in
`../tex/main-casimir-boundary-intertwiner.tex`, Lemma "Exact logarithmic
identities". This is a scalar differential expression; it is not the
Casimir of a separately specified holomorphic line-bundle representation.

## 2. Exact Noncompact Reproducing Return

For `0 < Re(s) < 1`, apply the actual integral, without discarding angular
dependence or choosing a new measure:

\[
 v_{s,\omega}(z)=(P_-f_{s,\omega})(z)
 =\int_{\mathbb B^2}K_-(z,w)f_{s,\omega}(w)\,d\mu_-(w).
\]

The result is explicit:

\[
 \boxed{v_{s,\omega}(z)=c_-(s)(1-z\cdot\bar\omega)^{-2s},\qquad
 c_-(s)=\frac{\Gamma(2s+1)\Gamma(3-2s)}2.}
\]

The holomorphic logarithm of `1-z.dot(conj(omega))` is fixed by its value
zero at the origin. Both Gamma arguments have positive real part in the
open strip, so `c_-(s)` is finite and nonzero.

### Derivation

By unitary covariance take `omega=(1,0)`. Coordinate rotations leave only
the powers of `z1` after integration. Set
`alpha_n=(n+1)(n+2)/2`. The weighted ball moments are

\[
 \int_{\mathbb B^2}(1-|w|^2)^{2s}|w_1|^{2m}\,d\mu_-(w)
 =\frac{2\Gamma(2s+1)m!}{\Gamma(m+2s+3)}.
\]

Expanding the two boundary factors, the coefficient of `z1^n` in the
return is

\[
 \alpha_n\frac{2\Gamma(2s+1)(2s)_n}{\Gamma(n+2s+3)}
 {}_2F_1(n+2s,2s;n+2s+3;1)
 =c_-(s)\frac{(2s)_n}{n!}.
\]

The last equality is [Gauss's summation formula](https://dlmf.nist.gov/15.4.E20).
The weighted moments follow from the [beta integral](https://dlmf.nist.gov/5.12.E1).
Here its convergence parameter is `3-2s`, with positive real part. Absolute
termwise integration is also valid: writing `sigma=Re(s)`, integration in
`w2` leaves a bound proportional to
`(1-|w1|^2)^(2 sigma+1) (1-|w1|)^(-4 sigma)`. Its radial integral is finite
for `sigma<1`. This justifies the calculation on the full open strip, not
just a finite jet or a numerical truncation.

### Reproduction, Norm, and Casimir on This Same Return

The returned function is holomorphic and integrable throughout the strip.
Using its power series and the unweighted ball moments gives

\[
 \boxed{P_-v_{s,\omega}=v_{s,\omega},\qquad C_-v_{s,\omega}=0.}
\]

The second identity follows because each antiholomorphic derivative is
zero. Thus the reproduction is exact, but it does not retain the scalar
Casimir value of `f`. Explicitly,

\[
 C_-P_-f_{s,\omega}-P_-C_-f_{s,\omega}
 =-4s(s-1)v_{s,\omega}\ne0
\]

in the open strip. Also `P_-f != f`: at the origin
`partial_(bar z_j) f = 2s omega_j`, whereas `v` is holomorphic.

The native Hilbert norm, where finite, is calculated rather than assigned:

\[
 \|v_{s,\omega}\|_-^2
 =|c_-(s)|^2\frac{2\Gamma(3-4\sigma)}{|\Gamma(3-2s)|^2},
 \qquad 0<\sigma<3/4.
\]

This is the reproducing-space norm for `dmu_-`, not the invariant-volume
scalar `L2` norm in which the radial Casimir has its self-adjoint realization.
No operator-domain claim is obtained by identifying those two different
measures.

Indeed, the squared-norm series is
`|c_-(s)|^2 * sum_n |(2s)_n/n!|^2 / alpha_n`. Its terms have asymptotic
order `n^(4 sigma-4)`, so the norm is infinite for `3/4 <= sigma < 1`.
The integral reproduction identity still holds there in the holomorphic
integrable class; it must not be mistaken for finite positive Hilbert
membership. This calculation places no claimed restriction on actual zeros.

The nonzero operator discrepancy is stronger than the current RH endpoint
needs. Keeping only that endpoint's imaginary diagonal gives, when the norm
is finite,

\[
 \operatorname{Im}\langle v,C_-v-4s(s-1)v\rangle
 =-8(\sigma-1/2)\operatorname{Im}(s)\|v\|_-^2.
\]

Its vanishing has **not** been established for all arithmetic roots. A full
operator identity is not being imposed as a replacement requirement.

### Applying the Existing Compact Tensor Transport

The earlier manuscript `../tex/main-dual-map-reproduction-preservation.tex`
already constructs `Pi` from ball moments and integer powers of `K_+`.
We can apply that specific map to the returned vector, rather than stopping
at an abstract compact inclusion. Set

\[
 d(m)=3\lceil m/3\rceil,\quad
 b_m=\sqrt{\frac{2d(m)!}{(d(m)-m)!(m+2)!}},\quad
 I_0=\{0\},\quad I_n=\{3n-2,3n-1,3n\}\ (n\ge1).
\]

The compact vector is explicitly

\[
 (V_{s,\omega})_n(z)=(\Pi v_{s,\omega})_n(z)
 =c_-(s)\sum_{m\in I_n}b_m\frac{(2s)_m}{m!}
                        (z\cdot\bar\omega)^m.
\]

For `0<Re(s)<3/4` this converges in the existing compact tensor Hilbert
range. With `P_c` its block reproducing projection,

\[
 P_c V_{s,\omega}=V_{s,\omega},\qquad
 \|V_{s,\omega}\|_c^2=\|v_{s,\omega}\|_-^2>0.
\]

The factors `b_m` are precisely those in the existing transport proof, not
new weights fitted to roots. That proof specifies the minimum-grade encoding;
it does not prove that the full pair-valued DRK event uniquely selects it.
Applying a verified map does not change that scope.

The scalar differential action calculated above transports to
`Pi(C_- v)=0`, not to `4s(s-1) V`. This does not identify `Pi C_- Pi^-1`
with an independently defined compact bundle Casimir or its domain. It shows
exactly what the **already calculated scalar action** contributes after this
existing transport. Thus this construction genuinely supplies reproduced
positive compact vectors in its stated parameter range, but does not supply
the rootwise arithmetic Casimir response on those same vectors.

## 3. The Manuscript's Signed Radial Root Vector

Averaging `f_(s,omega)` over unit boundary directions produces the existing
radial response. With `x=|z|^2` and `y=eps*x/(1+eps*x)`, its two readings are

\[
 F_{\varepsilon,s}(x)=\sum_{n\ge0}a_n(s)y^n
 ={}_2F_1(2-2s,2s;2;y).
\]

The full coefficient sequence is forced by the kernel-metric radial
differential expression:

\[
 \lambda=4s(s-1),\quad a_0=1,\qquad
 a_{n+1}=\frac{n(n+2)-\lambda}{(n+1)(n+2)}a_n.
\]

In particular,

\[
 F(y)=1-\frac\lambda2y+\frac{\lambda(\lambda-3)}{12}y^2+\cdots.
\]

The Casimir in the common coordinate is
`C F = -[y(1-y) F'' + (2-3y) F']`. Its coefficient at every order is

\[
 [y^n]CF=n(n+2)a_n-(n+1)(n+2)a_{n+1}=\lambda a_n.
\]

The recurrence is unique, has no truncation, and yields a convergent germ
for `|y|<1` by the ratio test (or a polynomial when it terminates). The
negative chart beyond this radius uses its analytic continuation along
the negative real axis. The solution has the exact reciprocal symmetry
`F_(eps,s)=F_(eps,1-s)`; a scalar germ alone therefore does not distinguish
the two reciprocal labels. The manuscript retains them in separate fiber
directions.

For the stated compact section kernel and measure,

\[
 P_+F_{+,s}=c_+(s)\,1,\qquad
 c_+(s)=\frac{720}{\Gamma(2s+4)\Gamma(6-2s)}.
\]

This is the earlier exact radial return, now applied to the constructed
coefficient sequence. Coordinate rotations eliminate the nonconstant
holomorphic kernel monomials. The remaining beta integral gives `c_+`.
Since `a1=-lambda/2 != 0` in the open strip, the returned constant is not
the original radial response. See
`../tex/main-exact-reproduction-root-compatibility.tex`, Proposition
"Exact radial return", for the complete integral evaluation.

## 4. What Is Formalized and What Is Not

`lean/KernelRootConstruction.lean` constructs the entire formal radial
series at each actual `ArithmeticRoot`. Lean checks the differential
operator coefficient formula, the eigen-equation at **every order**,
normalization, uniqueness, reciprocal symmetry, and inequality with every
constant section in the open strip. It uses no `Finsupp.single` for the
constructed response and adds no analytic or RH axiom.

The boundary limit, analytic convergence, Gamma integrals, and Hilbert norm
calculation above are written derivations, not claimed as Lean-certified
analysis. The accompanying tests independently check the new noncompact
projection coefficients by quadrature and the existing compact transport's
individual moment identities. Floating-point checks are not proofs
of root location or global DRK admission.

**Result:** there are explicit kernel-generated scalar root responses and
an exact reproducing return. The calculated return and the original
Casimir eigenresponse are different functions. The stated reproducing
integrals therefore do not yet construct a single positive, closed
arithmetic response with the required rootwise Casimir diagonal. This is
a calculation of these specified candidates, not a no-go theorem for an
enlarged DRK response carrier. No new carrier, pairing, or pair-valued
`T_K` is invented to make the two functions coincide.
The result concerns these scalar candidates only. It does not show that the
original arithmetic root construction is absent or defective.
