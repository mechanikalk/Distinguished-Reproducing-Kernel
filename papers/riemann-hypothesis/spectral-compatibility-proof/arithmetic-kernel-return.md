# Arithmetic Residual As A Reciprocal Gram Return

## Induced Action Versus Coordinate Pullback

The formal response action is already identified in `AlgebraicClosure.lean`.
With the injective jet readout J, `kernelPacketGenerator` is the restriction
of D to range(J), and `arithmeticScaleGenerator_eq_kernel_restriction` proves
`G = J.inverse * (D restricted to range(J)) * J` without an action-equality
premise. `arithmeticScaleGenerator_unique` proves that no other generator has
the same readout action. The arithmetic packet generator is therefore the
represented response generator. `arithmeticKernelJetReadout_scale_action`
identifies its full finite-packet scale action with the linear combination
of the derived kernel-response orbits.

The coordinate-pullback calculations below are separate: they apply the
homogeneous matrix to z and w in a two-point kernel function. Their Lean name
is now `arithmeticCoordinatePullback`, formerly `arithmeticKernelAction`.
Their conditional return tests are not missing hypotheses for the induced
generator identity and do not identify the formal generator with the full
pair-valued `T_K`.

## The Calculated Identity

The packet in `eq:Wroot` of
[main-grassroots-drk-spectral-closure.tex](../tex/main-grassroots-drk-spectral-closure.tex)
has, at scale \(b>0\), the matrix

\[
\chi=\exp((s-\tfrac12)\log b),\qquad
W_s(b)=\operatorname{diag}
 \left(\chi,\overline\chi^{-1},\frac{\overline\chi}{\chi}\right).
\]

This is the source's full three-entry matrix, not the earlier simplified
\(\operatorname{diag}(e^z,e^{-z},1)\) test. Direct multiplication proves
\(\det W_s(b)=1\) for every \(s\). Its first entry agrees with the existing
`rootScale` character on `rootVector`.

For any complex Gram matrix \(G\), its second diagonal returns as

\[
(W_s(b)^*G W_s(b))_{11}
=|\overline\chi^{-1}|^2G_{11}
=b^{1-2\Re s}G_{11}
=\mathcal R_b(s)G_{11}.
\tag{1}
\]

Indices are zero-based. The reciprocal entry is index 1. This calculation
does not assume a zero of any arithmetic function, a critical-line condition,
Gram preservation, or an isometric action. It is valid for arbitrary \(G\),
so it does not require an analytic root response to be a literal kernel section.

There is also a concrete kernel-section specialization. For any three compact
chart nodes \(z_i\), use the same signed kernel already formalized:

\[
G_{ij}=K_+(z_i,z_j),\qquad
G_{11}=(1+\|z_1\|^2)^3>0.
\]

No separately prescribed positive matrix or diagonal normalization is needed.
For these actual kernel pairings, (1) gives the calculated ratio

\[
\boxed{\frac{(W_s(b)^*G W_s(b))_{11}}{G_{11}}
=\mathcal R_b(s)
=\frac{|b^{-s}|^2}{b^{-1}}.}
\tag{2}
\]

The ratio is independent of the chosen nodes. Its definition in Lean uses
the matrix product and the signed kernel; it is not defined to equal
`denominatorResidual`. That equality is proved.

## The Existing Arithmetic Intertwiner

[Arithmetic Root Representation](../tex/main-arithmetic-root-representation.tex),
`eq:test-map` and `eq:exact-test-intertwiner`, already constructs

\[
(\mathcal T h)_\rho=\int_{\mathbb R}e^{(\rho-1/2)u}h(u)\,du,
\qquad (\tau_t h)(u)=h(u-t),
\]

and proves, by substituting \(u=v+t\),

\[
(\mathcal T\tau_t h)_\rho
=e^{(\rho-1/2)t}(\mathcal T h)_\rho.
\tag{4}
\]

This is not an unproved arithmetic covariance assumption.
`arithmeticTestResponse_translate` now proves (4) using the actual Bochner
integral, at every `ArithmeticRoot`, with no critical-line premise.
`arithmeticTestResponse_integrable` proves convergence at each root for
continuous compactly supported tests. `arithmeticTestResponse_packet_character`
identifies the multiplier with the first entry of the existing full packet.
The test response has type `ArithmeticRoot -> Complex`, not finite support;
no root is truncated. This addition does not formalize the note's l2 estimates,
multiplicity indexing, or the explicit-formula sum.

The same source distinguishes its reciprocal arithmetic form from the positive
compact-kernel pairing. Its `eq:exact-arithmetic-pairing` is

\[
Q[h,k]=\langle\mathcal T h,J\mathcal T k\rangle_0,
\qquad J e_\rho=e_{1-\bar\rho}.
\]

Thus the arithmetic intertwiner (4) is established. Identifying this
representation with transport in the native compact-kernel pairing is not
the change-of-variables identity and is not supplied by it. The local
Casimir intertwiner in `main-casimir-boundary-intertwiner.tex` is a further
proved differential identity, not an identification of these two pairings.

## Relation To The Existing Endpoint

For the kernel Gram specialization, Lean proves the exact equivalence

\[
(W_s(b)^*G W_s(b))_{11}=G_{11}
\quad\Longleftrightarrow\quad
\mathcal R_b(s)=1.
\tag{3}
\]

Thus a single reciprocal diagonal, at a single fixed \(b>0\), \(b\ne1\),
is sufficient for the existing scalar endpoint. Full matrix preservation,
a new global spectral operator, and preservation on all states are not
required by this implication. Only zeta roots are needed, not roots supplied
solely by the companion factor.

The new conditional endpoint
`riemannHypothesis_of_root_kernel_diagonal_return` demonstrates this use for
kernel-section packets. Its node assignment and `hreturn` are explicit inputs;
the file does not assert that those nodes instantiate the manuscript's full
analytic root readouts. For a more general native packet, (1) remains the
applicable identity, with cancellation whenever its retained diagonal is nonzero.

## What This Does Not Prove

The endpoint does not require constructing a full positive Gram matrix. Its
one-scale, rootwise scalar condition is enough. The theorem
`denominator_residual_at_zeta_roots_iff_RH` now proves that this precise
condition is equivalent to Mathlib's RH statement, using the already proved
arithmetic coverage. This equivalence is an endpoint audit, not a proof of RH.

Equations (1) and (2) identify a Gram return under the candidate arithmetic
action. They do not, by themselves, identify that candidate action with an
admitted pair-valued DRK closure event. In particular, kernel self-reproduction
\(\int KK\,d\mu=K\) is not the assertion \(W_s^*G W_s=G\).

The source's `eq:commonscaletransport` already describes its scale action as
exact. The proof of `eq:rootkernelinvariance` identifies its restriction with
the arithmetic packet action and then invokes the compact isometric readout.
That identification for every arithmetic root has not been supplied as a
proof term by either the scalar kernel-reproduction calculation or (1).

Accordingly, (3) is a precise reformulation of the existing `hclosed` input,
not its discharge and not a new independent condition. The coefficient
calculation is now explicit; rootwise preservation of the identified diagonal
is still unproved in this development. The file does not rename that input
"closure" and then treat it as established.

## Reusing The Closure Implication

The necessary closure condition is retained: preserving the identified
nonzero scalar self-pairing forces its squared-modulus multiplier to be one.
`denominatorResidual_one_of_kernel_diagonal_return` already proves this for
the concrete kernel-section readout. It does not require full matrix
preservation. An off-domain parameter failing that condition is not a
counterexample to the implication and is not used to reject exact closure.

What remains to be supplied is the arithmetic packet's closure premise in
that same readout. The original `DRKEquation.scalar_eq_one` returns the
maintained coefficient `E.c_eq_one`; it does not itself construct an
arithmetic closure event or identify the residual as its maintained
coefficient. `arithmeticKernelReadout` in `AlgebraicClosure.lean` now explicitly connects
the arithmetic root basis to the companion's normalized kernel-derived germ.
The map retains each individual root nontrivially, is uniquely fixed by the
normalized response equation, and intertwines the two Casimir actions.
The construction proves the response recurrence and normalization, not an
exact pair-valued closure event.
The manuscript's `eq:packetfixed` asserts the relevant closure. Translating
its packet-generation argument is the remaining task, not strengthening
closure to a global positive Gram requirement.

## Direct Response Accounting

The actual source-operator evaluation is now formalized separately in
`KernelGeneratedAction.lean` and specialized in `RootScalarClosure.lean`.
With the section operator and density operator defined by the DRK source,

\[
 (\mathsf P_\varepsilon f)(z)
 =\int K_\varepsilon(z,w)f(w)\,d\mu_\varepsilon(w),\qquad
 (\mathsf M_\varepsilon g)(z)
 =\frac{\int |K_\varepsilon(z,w)|^2g(w)\,d\mu_\varepsilon(w)}
 {K_\varepsilon(z,z)},
\]

the direct calculation gives

\[
 \mathsf P_\varepsilon(df)=d\,\mathsf P_\varepsilon f,
 \quad |\mathsf P_\varepsilon(df)|^2
 =|d|^2|\mathsf P_\varepsilon f|^2,
 \quad \mathsf M_\varepsilon(|df|^2)
 =|d|^2\mathsf M_\varepsilon(|f|^2).
\]

In particular, at the origin the section output is
`d * integral f dmu`, not an assigned normalized coefficient.
The squared factor is justified for the displayed squared observables.
The current formal root germ has not been identified with those observables
or with a globally integrable section. The manuscript's whole-state chart
leaves the content update `f_K` proposed rather than specifying it for that
germ. The scalar formula below is therefore retained as a diagnostic; its
interpretation as the rootwise `T_K` update is not established by the packet
matrix alone.

The canonical root response now lets us perform the scalar accounting without
choosing kernel nodes. Write

\[
\Phi_r=J e_r,\qquad
\chi_r(b)=[x^0]\bigl(\operatorname{kernelScaleOrbit}(r,\log b)\bigr)_1
        =e^{(r-1/2)\log b}.
\]

The packet reads this coefficient directly from the existing jet. Its
reciprocal entry, at Lean's index `1`, is \((\overline{\chi_r(b)})^{-1}\).
`reciprocalRootResponse` uses that entry directly; it has no independent
reciprocal coefficient. Its original quadratic action is

\[
\chi_r(b)^{-1}\,\bigl(\overline{\chi_r(b)}^{-1}\Phi_r\bigr)
=|\chi_r(b)|^{-2}\Phi_r
=b^{1-2\operatorname{Re}r}\Phi_r.
\]

Since the unscaled response has constant coefficient one, taking
that coefficient gives

\[
\chi_r(b)^{-1}\,\bigl(\overline{\chi_r(b)}^{-1}\Phi_r\bigr)=\Phi_r
\quad\Longleftrightarrow\quad
b^{1-2\operatorname{Re}r}=1.
\]

`reciprocalRootResponse_return_iff` proves this equivalence. The endpoint
`riemannHypothesis_of_reciprocal_root_response` uses this one equality at
actual zeta roots and reuses the existing scalar confinement proof. No native
norm or matrix-invariance assumption is involved in this coefficient step.

`arithmeticPacketFrame_from_response_jet` now holds by `rfl`: the packet uses
the already derived coefficient, rather than a second formula for it.
`kernelScaleOrbit_constant` evaluates the coefficient in exponential form.
This consolidates the source without changing the reproduction restrictions,
the packet entries, or the calculated response.

This calculation uses the squared magnitude of an entry of `W_r`; the matrix
alone does not identify that operation with `T_K` on the radial response.
For the existing exact-closure witness
`S`, the direct scalar connection now proves

\[
(S.\mathrm{closureOutput})_1(0,0)
=K_+(0,0)=1=[x^0]\Phi_r.
\]

The two zeros in the kernel evaluation are chart origins. The equality uses
the actual returned signed kernel, not an added scalar-one hypothesis.
`compactClosure_constant_eq_root_coefficient` formalizes this identification.
For the transformed response, the checked comparison is

\[
[x^0](\chi_r(b)^{-1}\overline{\chi_r(b)}^{-1}\Phi_r)
-(S.\mathrm{closureOutput})_1(0,0)
=b^{1-2\operatorname{Re}r}-1.
\]

`reciprocalRootResponse_return_iff_closure_coefficient` proves that equality
of the transformed and returned coefficients is exactly the rootwise
`hreturn` statement. It proves the equivalence, not either side separately.
Thus the original and initial-response normalizations are connected, while
the transformed-coefficient identification still needs a proof term. The
original `DRKEquation.scalar_eq_one` reads its defining `c_eq_one` field;
instantiating that field with the arithmetic residual would require this
same equality. No such instantiation is silently assumed here.

The calculated action is now explicit on an arbitrary response, so its
recursion is checked without redefining the one-step return. With
\(A_r\Phi=\chi_r(b)^{-1}\overline{\chi_r(b)}^{-1}\Phi\), the core proves

\[
A_r^n\Phi_r=\mathcal R_b(r)^n\Phi_r,
\qquad
n>0\quad\Longrightarrow\quad
\bigl(A_r^n\Phi_r=\Phi_r\ \Longleftrightarrow\ A_r\Phi_r=\Phi_r\bigr).
\]

The converse from a closed loop uses the nonnegative squared-modulus
multiplier and the proved normalization of \(\Phi_r\). The original
kernel's recursion and regenerated certificate are also retained in the
core. Neither calculation identifies these two operations by itself.

## Specializing The Geometric Response

The response-calculus source is
`papers/generalized-forces/tex/main.tex`, Sections 1--4 and the common jet in
Section 10. It defines the existing operator and its derivatives:

\[
T_K(\Sigma)=(K,\Sigma'),\qquad R_a=D_aT_K,\quad H_{ab}=D_bD_aT_K.
\]

The displacement formula and maintained-kernel condition are recorded in
`papers/unified-closure-response-equation/tex/main.tex`, equations
`eq:full-response` and `eq:kernel-defect`. The calculation below uses only the
compact-dual kernel, not that companion's downstream spacetime specializations.

### The Packet-Induced Path

Write \(s=\tfrac12+\beta+i\gamma\), \(t=\log b\), and
\(a_s=-2\beta=1-2\operatorname{Re}s\). The existing packet lift is

\[
W_s(t)=\operatorname{diag}
\left(e^{(\beta+i\gamma)t},e^{(-\beta+i\gamma)t},e^{-2i\gamma t}\right).
\]

In the affine chart \([z_1:z_2:1]\), its action on the fixed probe
\([0:1:1]\) is

\[
q_s(t)=\left(0,\frac{(W_s(t))_{11}}{(W_s(t))_{22}}\right)
=\left(0,e^{(-\beta+3i\gamma)t}\right).
\]

Indices on the matrix entries are zero-based, as in Lean. The denominator
is the existing determinant-line entry. Its norm is one by calculation;
no extra frame normalization is imposed. This is a test of the proposed
geometric action, not an assignment of an arithmetic root vector to a chosen
kernel section. The chart denominator has unit modulus, so the diagonal
cubic endpoint factor also has unit modulus; it cannot account for the
amplitude change calculated below. The probe is used on the compact branch,
not admitted as a boundary vector on the noncompact branch.

`arithmeticScaleReturn_exp` and `arithmeticScaleReturn_jet` prove

\[
r_s(t):=\|q_s(t)\|^2=|(W_s(t))_{11}|^2=e^{a_st},\qquad
\frac{d^n}{dt^n}r_s(t)=a_s^nr_s(t).
\]

### The Actual Kernel Jet

Evaluating the existing signed kernel, rather than defining a new operator,
gives

\[
\kappa_s(t):=K_+(q_s(t),q_s(t))=(1+r_s(t))^3,
\qquad\kappa_s(0)=8.
\]

`compactReciprocalProbe_kernel` proves this evaluation. Its exact first
response is

\[
\kappa_s'(t)=3(1+r_s(t))^2a_sr_s(t),\qquad
\kappa_s'(0)=12a_s.
\]

The finite expression also determines every higher response, since

\[
\kappa_s(t)=1+3e^{a_st}+3e^{2a_st}+e^{3a_st}.
\]

In particular, its second and third derivatives at zero are
\(24a_s^2\) and \(54a_s^3\). The Lean check covers the all-orders jet of
\(r_s\), the exact kernel evaluation, and the displayed first kernel derivative.

No phase term has been set to zero in the operator. The Hermitian diagonal
contracts away the phase. The comparison with the fixed chart origin has

\[
\Theta_s(t)=-\log|\widehat K_+(q_s(t),0)|
=\tfrac32\log(1+r_s(t)).
\]

The tangent is \(\dot q_s=(0,(-\beta+3i\gamma)q_{s,2})\). For the ordered
local comparison \(\widehat K_+(q_s(t+h),q_s(t))\), differentiation of its
phase gives the connection readout

\[
A(\dot q_s)=\frac{9\gamma r_s(t)}{1+r_s(t)}.
\]

The real normalizing factors do not contribute to this phase derivative.
These comparison formulas describe the geometric path. They do not yet prove
that its tangent is the closure-transport direction of an admitted arithmetic
state. In particular, neither configuration nor connection has been frozen
to obtain the diagonal calculation.

### Coordinate Variation Versus Closure Defect

The computed change along the probe is

\[
\kappa_s(t)-\kappa_s(0)
=(r_s(t)-1)(r_s(t)^2+4r_s(t)+7).
\]

It is not \((r_s(t)-1)\kappa_s(0)\). The earlier response-germ multiplier and
this cubic kernel evaluation have the same vanishing condition, but different
values and derivatives. Lean proves both the finite and first-response tests:

\[
t\ne0:\quad\kappa_s(t)=\kappa_s(0)
\iff\operatorname{Re}s=\tfrac12,
\qquad
\kappa_s'(0)=0\iff\operatorname{Re}s=\tfrac12.
\]

`riemannHypothesis_of_compact_kernel_response` consumes only the latter
first-response equality at actual zeta roots. It introduces no norm,
independent Gram matrix, or new definition of \(T_K\).

This conditional test is not the maintained-kernel defect. Exact return
identifies the returned kernel with K as a function. Evaluating that function
at moving arguments still differentiates those arguments. The earlier
description of this as merely a missing identification with
\(P_K(D_tT_K)\) was incomplete: the coordinate-derivative contribution must
also be accounted for.

### Connection To The Original Closure Definition

The Lean file now imports `Drk/Papers/Common/Reproduction.lean` and uses its
existing `ExactClosedState`, not a new root-admission interface.
`compactKernelClosureProblem` sets its point type to the existing compact
chart and its kernel to the existing `signedKernel 1`. For a supplied exact
closure witness S, the original `closureOutput_eq_kernel_closedState` proves

\[
\pi_1T_K(\Sigma)=K_+,
\qquad C(K_+)=K_+.
\]

These are `compactClosure_kernel_component` and
`compactClosure_operator_kernel`. Rewriting by the first equality gives
`compactClosure_arithmetic_probe`, for the already defined arithmetic root r:

\[
(\pi_1T_K(\Sigma))(q_r(t),q_r(t))
=K_+(q_r(t),q_r(t))=(1+e^{(1-2\operatorname{Re}r)t})^3.
\]

No root-preservation hypothesis is used in this rewrite. S is still a supplied
exact closure witness; evaluation at a root-indexed point does not construct
that root as a member of S's produced state.

For a family of exact closure witnesses, write \(K_t=\pi_1T_K(\Sigma(t))\).
The original equality gives \(K_t=K_+\) at every t. The new Lean results prove
all three consequences:

\[
\frac{d}{dt}K_t(z,w)=0\quad\text{at fixed }z,w,
\]
\[
\left.\frac{d}{dt}\operatorname{Re}K_t(q_s(t),q_s(t))\right|_{t=0}
=12(1-2\operatorname{Re}s),
\]
\[
K_t(q_s(t),q_s(t))-K_+(q_s(t),q_s(t))=0.
\]

The first and third are exact reproduction with zero kernel defect. The
second includes coordinate motion in the same returned kernel. Thus zero
closure defect has been formally connected to this evaluation, but it does
not by itself set the second expression to zero. Such stationarity requires
preservation under the particular packet-induced coordinate action, beyond
equality of the returned and original functions. Neither a separate Gram
matrix nor a new positivity axiom is introduced here.

### The Separate Coordinate Pullback Of K

`arithmeticChartAction` now implements the existing packet's affine action
on every chart point, not only the earlier diagonal probe. Write
\(d=(W_s(t))_{22}\) and

\[
g_{s,t}(z)=\left(\frac{(W_s(t))_{00}}d z_1,
                    \frac{(W_s(t))_{11}}d z_2\right).
\]

`arithmeticCoordinatePullback` is its forward homogeneous pullback:

\[
(W^\sharp_{\varepsilon,s,t}F)(z,w)
=(d\overline d)^{3\varepsilon}F(g_{s,t}(z),g_{s,t}(w)).
\]

The factor includes both endpoints. For this particular diagonal packet,
the previously calculated determinant-line entry has modulus one, so
\(d\overline d=1\). `arithmeticCoordinatePullback_apply` proves the cancellation;
it is not imposed by dropping the bundle factors. This definition acts on
affine kernel formulas. For the noncompact sign, it does not assert that an
arbitrary off-line packet maps the unit ball to itself.

Put \(r_s(t)=e^{(1-2\operatorname{Re}s)t}\). The full signed-kernel calculation is

\[
(W^\sharp_{\varepsilon,s,t}K_\varepsilon)(z,w)
=\left[1+\varepsilon\left(
r_s(-t)z_1\overline{w_1}+r_s(t)z_2\overline{w_2}
\right)\right]^{3\varepsilon}.
\]

This is `arithmeticCoordinatePullback_signedKernel`. On the critical line both
coefficients equal one, so the same action preserves either signed formula.
For the compact sign and \(t\ne0\), Lean proves the converse as well:

\[
W^\sharp_{+,s,t}K_+=K_+
\quad\Longleftrightarrow\quad\operatorname{Re}s=\tfrac12.
\]

Necessity follows by evaluating the function equality at \((0,1),(0,1)\);
sufficiency is proved for all z,w, not inferred from one diagonal value.
The earlier probe expression is thus an evaluation of this coordinate
pullback on K. It is not an evaluation of the restricted response generator.

The original exact-closure witness supplies \(C(K_+)=K_+\).
`compactClosure_coordinate_pullback_of_identification` composes this with
the additional identification used by this coordinate-pullback route:

\[
W^\sharp_{+,s,t}K_+=C(K_+).
\]

Equality on K suffices; equality of the operators on arbitrary functions is
not required. When the original witness is already for
\(C=W^\sharp_{+,s,t}\), `compactClosure_coordinate_pullback_forces_line`
uses that witness directly, without a separate preservation premise.

`riemannHypothesis_of_coordinate_pullback_closure` is the corresponding
conditional endpoint. It takes original `Drk.ExactFixedPoint` witnesses for
this calculated action at the covered arithmetic roots and derives the
existing RH endpoint. These witnesses have not been constructed from the
arithmetic zero condition. Substituting this action into the reproduction
problem specifies which closure must be proved; it does not prove that
closure exists. The source-action identification is now explicit, rather
than being described as an independent readout requirement.

### Recursive Reproduction

`compactClosure_kernel_recursion` uses the original witness's kernel-component
map C, without introducing another closure object:

\[
C^{\circ n}(K_+)=K_+\qquad(n\ge0).
\]

`compactClosure_construction_recursion` consequently proves, for any specified
construction G from this kernel,

\[
G(C^{\circ n}(K_+))=G(K_+).
\]

Thus a construction from the same returned kernel regenerates the same value.
If that value is an operator, the equality identifies the regenerated operator;
it does not yet identify its application to K with C(K).

The certificates themselves are now transported as well. Given the original
certificate S for C and an equality \(D(K_+)=C(K_+)\),
`compactClosure_reuse` constructs an original `Drk.ExactClosedState` for D.
It retains S's state type, input, output, and pair-valued transform and proves
the required kernel-component equality by composition. The output remains
definitionally the same (`compactClosure_reuse_output`). There is no new
admission or recertification premise.

Applying this to \(D=C^{\circ n}\) constructs every iterated certificate from
S. In the original proposition-level notation, Lean proves

\[
\operatorname{ExactFixedPoint}(K_+,C)
\quad\Longleftrightarrow\quad
\forall n\ge0,\ \operatorname{ExactFixedPoint}(K_+,C^{\circ n}).
\]

This is `compactClosure_first_iff_all_iterations`. For an operator constructor
G with a first certificate for \(C=G(K_+)\),
`compactClosure_regenerated_certificate` rewrites
\(G(C^{\circ n}K_+)\) back to \(G(K_+)\) and returns that same certificate.
Constancy of the generated operator and reuse of its certification are
consequences, not assumed laws.

`riemannHypothesis_of_identified_coordinate_pullback` connects this certificate
reuse to the arithmetic endpoint using one original S and the first identity
\(W^\sharp_{+,\rho,t}K_+=C(K_+)\). This identity is still the explicit input
`hpullback`; the construction does not claim to derive it from the arithmetic
zero equation. The earlier `hclosed` parameter likewise describes first
certification per root, not repeated certification at later stages.

The arithmetic feedback is also iterated explicitly, using the existing action
and its endpoint factors, not a new recursion rule. The chart orbit has
coordinates \((a^n z_1,b^n z_2)\), where a and b are the existing homogeneous
coordinate ratios. For every kernel function F,

\[
(W^\sharp)^{\circ n}F(z,w)
=F(g_{s,t}^{\circ n}z,g_{s,t}^{\circ n}w).
\]

At the compact probe, `arithmeticCoordinatePullback_iterate_probe` gives

\[
\big((W^\sharp_{+,s,t})^{\circ n}K_+\big)((0,1),(0,1))
=\big(1+r_s(t)^n\big)^3.
\]

The displayed value is real; Lean checks its real component. Since
\(r_s(t)>0\), for \(n>0\) and \(t\ne0\) the exact finite return test is

\[
(W^\sharp_{+,s,t})^{\circ n}K_+=K_+
\quad\Longleftrightarrow\quad\operatorname{Re}s=\tfrac12.
\]

This is `arithmeticCoordinatePullback_recursive_return_iff`. Iteration preserves an
already established closing return; defining the feedback recursion alone
does not establish that its endpoint equals K. No new rootwise premise is
added to prove these recursion identities, and the existing conditional RH
endpoint is not relabeled as unconditional.

There is a source-version distinction relevant to the full state recursion.
In `papers/no-free-parameters/tex/no-free-parameters-hybrid.tex`, the definition
of reproductive closure requires a further successful event

\[
T_K(\Sigma')=(K,\Sigma''),\qquad\Sigma'\subsetneq\Sigma''.
\]

The RH draft's `eq:fixedpoint` instead writes
\(T_K(\Sigma')=(K,\Sigma')\). These are not the same state-level condition.
The current imported `Drk.ExactClosedState` records one closure event and
kernel preservation, not the newer manuscript's full reproductive-state
chain. This distinction does not create another obligation to recertify an
already certified kernel action: the explicit certificate constructions above
resolve that issue. They do not identify the richer states at different
stages. The prior explanation overstated state-level recursion as a remaining
obstacle to static kernel recertification. Neither source manuscript nor the
shared closure types is altered here.

### Direct First-Order Scale Response

The direct route does not use the coordinate-conjugation construction below.
It starts with the already formalized kernel response

\[
\mathcal C_K\Phi_s=4s(s-1)\Phi_s,\qquad \Phi_s(0)=1.
\]

The source normalization is the boundary identity
\(\mathcal C_-\mathcal P=\mathcal P(4\partial_t^2-I)\) in
`main-casimir-boundary-intertwiner.tex`, equation `eq:intertwiner`.
This does not assert that the boundary map is invertible. The following is a
first-order realization of that quadratic scale relation on formal response
jets, not an identification of the full pair-valued state update with a scalar
Casimir or reproducing integral.

The same source defines this boundary map directly from the kernel:

\[
p_\omega(z)=\lim_{a\uparrow1}
 \frac{|K_-(z,a\omega)|^{2/3}}{K_-(z,z)^{1/3}},\qquad
(\mathcal P h)(z)=\int_{S^3}p_\omega(z)
 h(2\log p_\omega(z))\,d\sigma(\omega).
\]

Its first scale-jet readout is
\(\mathcal J^{(1)}h=(\mathcal P h,\mathcal P h')\).
The source's differential identity gives

\[
\frac{\mathcal C_K\mathcal P h+\mathcal P h}{4}
=\mathcal P h''.
\]

This explains the first-order realization without choosing a square root of
an operator: the derivative of the first component is the second component,
and the derivative of the second component is determined by the displayed
kernel identity. The boundary-integral calculation and its identification
with the normalized radial solution are in the source note; the Lean
construction below formalizes the resulting response-jet algebra and ODE,
not the full integral transform. The scale variable is the existing
kernel-derived logarithmic variable, not a new physical-time coordinate or
a conjugation of the maintained kernel.

Keep a response and its first scale derivative as a pair (f,g), and set

\[
D_K(f,g)=\left(g,\frac{\mathcal C_Kf+f}{4}\right).
\]

Consequently \(D_K\mathcal J^{(1)}h=\mathcal J^{(1)}h'\) at the source's
smooth boundary-response level. For \(h_s(t)=e^{(s-1/2)t}\), the source gives
\(\mathcal P h_s=\Phi_s\); hence the first-jet datum used below is exactly
\(\mathcal J^{(1)}h_s\), including its branch information.

This one operator is independent of s. Its square is calculated directly:

\[
(4D_K^2-I)(f,g)=(\mathcal C_Kf,\mathcal C_Kg).
\]

On the s band, an exponential rate a must therefore satisfy

\[
4a^2-1=4s(s-1)
\quad\Longleftrightarrow\quad
a=s-\tfrac12\ \text{or}\ a=-(s-\tfrac12).
\]

Both possibilities matter: the existing radial recurrence gives
\(\Phi_s=\Phi_{1-s}\). A scalar response alone does not select one first-order
rate. The existing arithmetic label selects the first-jet initial datum

\[
v_s=\bigl(\Phi_s,(s-\tfrac12)\Phi_s\bigr),\qquad
D_Kv_s=(s-\tfrac12)v_s.
\]

This datum retains the original scalar response as its first component; it
does not claim that its initial derivative follows uniquely from that scalar
component. The full jets distinguish all parameters: \(v_s=v_q\) iff s=q.

The scale orbit is derived by solving the band system. For scalar coefficients
f(t),g(t), put a=s-1/2. The equations are

\[
f'=g,\quad g'=a^2f,\quad g(0)=af(0).
\]

Then h=g-af satisfies h'=-ah and h(0)=0. Differentiating the integrating
factor \(e^{at}h(t)\) proves h=0; differentiating \(e^{-at}f(t)\) proves

\[
f(t)=e^{(s-1/2)t}f(0),\qquad g(t)=(s-1/2)f(t).
\]

`kernelScaleBand_unique` proves this initial-value uniqueness, and
`kernelScaleOrbit_coefficient_ode` checks the orbit \(e^{(s-1/2)t}v_s\)
against \(D_K\) at every formal coefficient. Only after this calculation is
the orbit matched with the existing arithmetic `rootScale` action.

The linear readout \(J^{(1)}e_\rho=v_\rho\) satisfies
\(D_KJ^{(1)}=J^{(1)}D_{\rm arith}\) on the whole finite arithmetic core.
Its first component is the old readout J. It is injective, because distinct
root parameters give distinct first-order eigenvalues and nonzero eigenjets.
This rules out loss of finite root combinations at this formal-jet stage;
it is not a Hilbert-completion or zero-divisor determinant theorem.

The root readout is also characterized by its equation, not just assigned a
matching label. For \(v=(f,g)\), \(f(0)=1\) and
\(D_Kv=(\rho-\tfrac12)v\) imply
\[
  g=(\rho-\tfrac12)f,\qquad
  \mathcal C_Kf=\bigl(4(\rho-\tfrac12)^2-1\bigr)f
               =4\rho(\rho-1)f.
\]
The existing normalized radial uniqueness theorem gives \(f=\Phi_\rho\),
hence \(v=v_\rho=J^{(1)}e_\rho\).
`kernelScaleJet_unique` and `arithmeticKernelJetReadout_root_iff` prove this
link. A response already known to satisfy this first-order equation and
normalization needs no additional readout-identification assumption. This
characterization does not assert that an unspecified `stateClosure` output
satisfies those equations.

This identification also commutes with every finite response recursion:
\[
  D_K^nJ^{(1)}u=J^{(1)}D_{\rm arith}^n u,
  \qquad D_K^n v_s=(s-\tfrac12)^n v_s.
\]
The base case is the unchanged readout. For the induction step, apply the
same generator to the previous identity and use
\(D_KJ^{(1)}=J^{(1)}D_{\rm arith}\); on a root jet use
\(D_Kv_s=(s-\tfrac12)v_s\) and linearity. Lean checks these as
`arithmeticKernelJetReadout_recursive_response` and
`kernelScaleJet_recursive_response`, without another admission hypothesis.
These are iterates of the scale-response generator, not iterates of the
pair-valued closure transform.

The normalized zeroth coefficient of the first orbit component is
\(c=e^{(\rho-1/2)t}\). Substituting it into the existing reciprocal and
determinant-line formulas gives the same matrix
\(\operatorname{diag}(c,\bar c^{-1},\bar c/c)\).
`arithmeticPacketFrame_from_response_jet` checks this identity directly.

This closes the formal first-order response and arithmetic-character match
without a coordinate change, a new covariance assumption, or a chosen Gram
matrix. It does not yet identify this flow with the original \(T_K\) action
on the generated root responses, nor prove that its root orbits preserve the
native compact kernel pairing. Agreement on those responses is sufficient;
equality of generators on arbitrary states is not required. These properties
cannot be obtained by renaming this first-order realization as the full DRK
operator; the conditional RH endpoint is unchanged.

The source dependency is explicit: the original DRK paper defines the
simultaneous closure event in
`papers/no-free-parameters/tex/no-free-parameters-hybrid.tex:143`, and
`papers/generalized-forces/tex/main.tex:190` defines the response hierarchy
as derivatives of that transform. These definitions support deriving jets
from an admitted closure action; they do not themselves identify the
formal scale generator above with its state derivative. The recursion
proved here adds no reverse-reconstruction assumption.

### The Closure Operator In Arithmetic Coordinates

Let \(A=W^\sharp_{+,s,t}\) be the already calculated homogeneous pullback,
with its existing endpoint factors. Reversing the logarithmic scale supplies
its inverse; `arithmeticChartAction_inverse` and
`arithmeticCoordinatePullback_inverse` prove this without a line condition.

The same closure operator in the transformed coordinates is

\[
C^A=A\circ C\circ A^{-1},\qquad K^A=AK.
\]

Consequently the coordinate diagram commutes:

\[
C^A\circ A=A\circ C,
\qquad
(C^A)^{\circ n}(AF)=A(C^{\circ n}F).
\]

These are `arithmeticConjugatedClosure_intertwines` and
`arithmeticConjugatedClosure_iterates`. They are calculated from the inverse
action, not supplied as covariance assumptions. In particular,

\[
C(K)=K\quad\Longrightarrow\quad C^A(K^A)=K^A.
\]

The full certificate also transports. For the original pair-valued transform
\(T\) stored in a witness S, define its coordinate expression by

\[
T^A(\Sigma)=\bigl(A(\operatorname{pr}_1 T(\Sigma)),
                        \operatorname{pr}_2 T(\Sigma)\bigr).
\]

`arithmeticTransportedClosure` constructs the existing `Drk.ExactClosedState`
type using this expression. All state labels, membership witnesses, and the
extra produced-state witness are retained. Its output is exactly
\((AK,\Sigma')\), and `arithmeticTransportedClosure_return` proves

\[
A^{-1}\operatorname{pr}_1 T^A(\Sigma)=K.
\]

Thus coordinate transport and return need no new certificate, and recursive
recertification survives the same change of coordinates. This construction
transports a given closure event; it does not instantiate the original event
from an arithmetic zero or a new, freely chosen state transform.

What cannot be erased by unfolding is the distinction between \(C^A\) and
\(A\), or between the coordinate expression \(AK\) and \(K\) at the same
arguments. The existing explicit calculation gives, for \(t\ne0\),

\[
\operatorname{pr}_1 T^A(\Sigma)=K
\quad\Longleftrightarrow\quad
AK=K
\quad\Longleftrightarrow\quad \operatorname{Re}s=\tfrac12.
\]

`arithmeticTransportedClosure_same_kernel_iff` proves this with the constructed
certificate. Coordinate conjugation therefore establishes the same-object
fixed-point statement, but does not by itself establish that the arithmetic
action is an active symmetry of the original kernel. No stronger Gram-matrix
condition is added. The results are for the compact affine kernel expression;
they make no noncompact ball-admission claim and do not replace the original
pair-valued DRK by its reproducing integral.

### The Common Kernel Source

The common origin of the arithmetic function and the response calculus is not
being replaced by an independent-object premise. The manuscript's stated chain
in `main-grassroots-drk-spectral-closure.tex` is

\[
K\longrightarrow\mathfrak D_K(s)
\longrightarrow\mathcal Z_K(s)
\longrightarrow\mathfrak X_K(s)
\longrightarrow\mathcal L_\omega(s)
\longrightarrow\mathcal I_\omega u_{\rho,j}.
\]

The labels are `eq:jointpencil`, `eq:ZK`, `eq:XK`,
`eq:characteristicpencil`, and `eq:rootcoremap`. Immediately after
`eq:characteristic`, the source explicitly distinguishes the local block
pencil, which generates an inverse determinant, from the characteristic
pencil, which realizes the zeros of its completed continuation. The latter
is then transported by the root-core map and graph lift.

The Lean jet readout now gives the actual restricted response generator,
including its uniqueness. That action identity is established. The coordinate
pullback calculation evaluates a different map and cannot be substituted for
the induced action merely because its matrix uses the same character. Neither
construction by itself identifies the formal generator with the original
pair-valued closure transform.

The source does explicitly state packet admission in `thm:generated`,
`eq:packetfixed` (lines 1073--1108). Its final inference applies fixed-point
reproduction to the generated graph packet. This is the earlier argument to
verify, not a newly imposed admission criterion.

The separate coordinate-pullback comparison can be tested against the original
closure witness S. Here A denotes `arithmeticCoordinatePullback`, not the induced
packet generator. At the fixed compact probe p=(0,1), the same kernel has
\[
  (C K)(p,p)=K(p,p)=8,\qquad
  (A_{s,t}K)(p,p)=\bigl(1+e^{(1-2\operatorname{Re}s)t}\bigr)^3.
\]
`arithmeticCoordinatePullback_closure_probe_defect` verifies their difference,
including the packet's endpoint factors. For nonzero t,
`arithmeticCoordinatePullback_eq_closure_iff` proves
\[
  A_{s,t}K=C K\quad\Longleftrightarrow\quad\operatorname{Re}s=\tfrac12.
\]
Finally, `coordinate_pullback_identification_iff_RH` proves that the precise
`hpullback` hypothesis at the covered zeta roots is equivalent to RH, with the
original closure witness already supplied. This equivalence neither proves
that hypothesis nor refutes the proposed route. In particular, it makes no
claim that an off-line arithmetic root exists. This coordinate-pullback endpoint
remains conditional. It is not the theorem identifying the induced packet
action, and its premise is not imposed on that identification.

## Lean Contents

[RootScalarClosure.lean](RootScalarClosure.lean) consolidates the packet matrix,
its determinant-one proof and root-character match, the reciprocal norm
calculation, the normalized response, and the original exact-closure coefficient
comparison. Its single scalar-cancellation lemma compares the same returned
value with closure and the calculated scalar multiple. The rootwise endpoint
and its hypotheses are unchanged.

[ArithmeticKernelReturn.lean](ArithmeticKernelReturn.lean) imports this core
and retains the test-response integral, its convergence and translation
intertwiner, the compact-chart path and its exact kernel first response,
actual kernel Gram diagonals, (1)--(3), and the diagnostic applications to
the existing RH endpoint. Its diagonal-return proof reuses the core's scalar
cancellation. It also imports the original exact-closure witness,
identifies its returned kernel at the arithmetic probe, and distinguishes
fixed-argument response from moving-argument response. The homogeneous coordinate
pullback on the signed kernel includes its endpoint factors and is the identity
at zero scale. Its identification with the original closure action is needed
only on K. A new conditional endpoint consumes original exact-closure
witnesses for this action. It adds no carrier classes or axioms and retains
the earlier endpoints. The recursive kernel return, invariance of constructions
from that return, exact arithmetic feedback, and its finite-return criterion
are also proved.
The same first certificate is explicitly reused for iterated and regenerated
kernel actions. No axiom or per-iteration certification premise is added.

The standard check compiles the five local files and the reused kernel-response
companion with warnings treated as errors, and prints their axiom dependencies.
The consolidation adds no axioms or unfinished proofs. The checks verify the
stated identities and conditional implication, not an unconditional RH proof.
