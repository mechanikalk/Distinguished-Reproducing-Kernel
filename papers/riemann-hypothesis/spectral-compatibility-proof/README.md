# Spectral Compatibility Proof

The scalar route is consolidated in [RootScalarClosure.lean](RootScalarClosure.lean).
It imports the three existing arithmetic, algebraic, and kernel-reproduction
modules, including the existing kernel-response companion. All reuse FPL's
Lean 4.29.1 / Mathlib v4.29.1 environment without new carrier classes or
transport interfaces.

`ArithmeticKernelReturn.lean` imports this core and retains the Gram and
coordinate diagnostics. Existing theorem names remain available through that
import. `KernelCoreTransport.lean` remains supplementary. The standard check
still compiles the Gram and coordinate diagnostics as regression coverage.

## Current Scope

The source operator evaluation is in
[KernelGeneratedAction.lean](KernelGeneratedAction.lean), using the explicit
section and density operators in the current DRK manuscript's
`generated-operators.tex`. The maintained kernel and its signed section
measure occur directly in the integrals. The resulting calculation is
`P_eps(d*f) = d*P_eps(f)` for section coefficients. A squared-modulus factor
occurs in a squared observable or when the density input is itself `|d*f|^2`,
not by applying the section operator to `f`.

`reciprocalSectionResponse_calculation` and `reciprocalSectionResponse_origin`
specialize the actual section integral using the existing packet entry.
`reciprocalSectionResponse_squared_readout` and
`reciprocalDensityResponse_calculation` derive the residual factor in the
corresponding squared quantities. These are typed evaluations on functions;
they do not identify the formal arithmetic radial germ as an integrable
section or a density. The source's `whole-state-response.tex` still calls
`f_K` a proposed content update. Consequently the old `reciprocalRootAction`
on formal series remains a diagnostic, not a derived evaluation of `T_K`.

The reduced kernel operator is now explicit in
[ExactKernelReproduction.lean](ExactKernelReproduction.lean).
`noncompactMomentClosure` and `compactMomentClosure` calculate each returned
coefficient from the current coefficients and the already evaluated integral
moments. Their `first_return` theorems calculate the initial return, and their
`recursion` theorems feed each returned value into the next pass. Neither takes
a closure certificate, a separately chosen operator, or `hreturn` as input.
The reconstruction theorems return the signed kernel on both branches, using
the convergent expansion on the noncompact branch and all compact degrees.

This is the angularly reduced kernel-component computation. The full C2
integral reduction and the pair-valued state update are not thereby formalized.
In particular, `reciprocalRootAction` is still a distinct quadratic packet
calculation, not a proved specialization of this reproducing operator.
`compactMomentReturn_root_normalization` connects the computed return to the
unscaled root germ's normalization without a supplied closure witness.
`reciprocalRootResponse_moment_return_defect` computes the difference from the
quadratically scaled germ; it does not assert that difference vanishes.

The conditional rootwise scalar calculation is retained:

One cancellation lemma, `scalar_coefficient_one_of_exact_return`, now handles
the inference `returned = K`, `returned = c * K`, `K != 0` implies `c = 1`.
Both the canonical response and the kernel-diagonal calculation reuse it.
For the same calculated return, exact closure supplies preservation; a second
preservation law is not required. This refactor does not establish that the
quadratic root response is the maintained component of a DRK closure event.

The older abstract recursion helpers remain available. For the original closure
witness, `compactClosure_kernel_recursion` proves `C^[n] K = K`, and
`compactClosure_regenerated_certificate` reuses that same witness after
regenerating its operator. This helper propagates a supplied certificate; it
does not construct its first certificate. The new moment calculation above
proves its own first return instead. For the calculated quadratic root action,
`reciprocalRootAction_iterate` proves that iteration multiplies the response by
`denominatorResidual b r.val ^ n`. The one-step response definition is unchanged.
`reciprocalRootResponse_loop_iff` proves that any nonempty closed loop of this
action is equivalent to one-step return; its multiplier is nonnegative, so
no nontrivial root-of-unity multiplier is possible. This proves the recursion
and the loop criterion, not that every arithmetic root's loop closes.

The packet now reads its scale character directly from coefficient zero of
`kernelScaleOrbit`; it no longer restates that character's exponential formula.
`arithmeticPacketFrame_from_response_jet` is proved by `rfl`, while
`kernelScaleOrbit_constant` computes its existing exponential value.
The response uses the existing reciprocal packet entry directly, without a
second local coefficient name. No reproduction restriction or return formula
has been changed, and this source consolidation does not discharge `hreturn`.

1. `arithmeticKernelReadout_normalized` proves that each root response has
   constant coefficient one.
2. `reciprocalRootResponse_eq_residual` and `reciprocalRootResponse_constant`
   calculate its reciprocal return factor exactly.
3. `denominatorResidual_one_iff` turns coefficient-one return at one nontrivial
   positive scale into the critical-line conclusion.
4. `riemannHypothesis_of_reciprocal_root_response` connects that calculation to
   the proved arithmetic zero coverage.

This route requires no whole-packet norm preservation, global readout,
transport construction, or full pair-valued `T_K` closure. The native transport
module's premises are not obligations of this route. The scalar endpoint's
`hreturn` is a proof argument to supply from the rootwise identification, not
an assertion that this must be an independent mathematical assumption.

The original returned kernel is now connected directly to the scalar route:
`compactClosure_constant_eq_root_coefficient` proves that its normalized
constant term equals the unscaled root response's constant coefficient.
`reciprocalRootResponse_closure_coefficient_defect` calculates the transformed
coefficient minus that returned constant term as `denominatorResidual b r.val - 1`.
`reciprocalRootResponse_return_iff_closure_coefficient` proves that identifying
those two coefficients is exactly what supplies `hreturn`. This uses the
existing exact-closure witness, not a new coefficient-one field or transport
interface. The normalization identification is proved; the transformed
coefficient identification remains unproved. No unconditional RH theorem is
claimed by this connection.

## Paper

- Source: [main-spectral-compatibility-proof.tex](../tex/main-spectral-compatibility-proof.tex)
- PDF: [Spectral_Compatibility_Compact_Dual.pdf](../pdf/Spectral_Compatibility_Compact_Dual.pdf)

The retained chain is arithmetic zero coverage, spectral compatibility, and
the Casimir confinement identity. Earlier manuscripts are unchanged.

## Checked Mathematics

`SpectralCompatibility.lean` proves:

- The real and imaginary parts of `casimir s = 4 * s * (s - 1)`.
- The radial potential's pointwise lower bound by one.
- `casimir s` belongs to the real ray `(-infinity, -1]` exactly when
  `s.re = 1/2`, including real parameters.
- That ray equals the range `-1 - t^2` for real `t`.
- Equivalence of zero-set spectral inclusion and resolvent-set nonvanishing.
- Kernel-core covariance by projecting the common graph action.
- Critical-line confinement from covariance, the retained root character,
  and compact norm preservation at one nonzero logarithmic scale.
- Spectral compatibility derived from those identities for all covered roots.
- Mathlib's actual `RiemannHypothesis` through this covariance route, without
  taking spectral compatibility as a separate hypothesis.
- The mod-4 character `chi4`, the product `gaussianZeta = zeta * L(chi4)`, and
  the completed product `arithmeticXi`, used only in the open critical strip.
- Strip location of every nontrivial zeta zero, from Mathlib's completed
  functional equation and closed-half-plane nonvanishing.
- Equality of the completed product's and Gaussian factor's zero sets in the
  strip, followed by zeta-zero coverage. These are proofs, not inputs.
- A basis vector for every distinct strip root and the diagonal action
  `rootScale t e_r = exp((r - 1/2)t) * e_r`, with identity and composition laws.
  No critical-line condition is imposed on the root index.
- A concrete determinant-one compact stabilizer and invariance of both signed
  affine kernel formulas under that action.
- Its fixed action on scalar radial responses, and the failure of the literal
  kernel-section readout to intertwine a nonreal on-line root character.
- The determinant, positive Gram equation, and exact coercive norm defect of
  the reciprocal pair embedded in the three-dimensional homogeneous frame.

## Integrated Earlier Results

The arithmetic formula is the retained expression in
[the minimal paper](../tex/main-spectral-compatibility-proof.tex),
equation `eq:arithmetic`. The finite-support action is the core of
[the arithmetic root representation](../tex/main-arithmetic-root-representation.tex),
equation `eq:global-scale`. It uses distinct roots because multiplicities are
irrelevant to confinement; it does not formalize the regularized determinant.

The same arithmetic note's `eq:exact-test-intertwiner` is proved directly in
`ArithmeticKernelReturn.lean`: translating a test by `h(u-t)` multiplies its
actual Mellin integral at each root by `exp((r-1/2)t)`. Integrability is proved
for continuous compactly supported tests. The multiplier is identified with
the existing packet's first entry, without a critical-line hypothesis.
The response is indexed by every root, not truncated to finite support.
This formalizes the pointwise arithmetic intertwiner, not the note's l2
estimates or identification with the native compact-kernel pairing.

The common graph identities come from
[the earlier manuscript](../tex/main-grassroots-drk-spectral-closure.tex),
labels `eq:graphscale`, `eq:roottransportintertwiner`, and
`eq:compactrooteigencharacter`. The existing covariance lemma projects them
to the same compact normed space. There is no norm switch in the Lean argument.

## Canonical Root Readout

`AlgebraicClosure.lean` imports the existing `KernelRootConstruction.lean`
from the companion development without changing or copying it. The new map is

\[
J\left(\sum_r c_r e_r\right)=\sum_r c_r\Phi_r,
\qquad \Phi_r=\texttt{kernelRootGerm}(r).
\]

The response is the previously calculated full formal series in
`y = eps*x/(1+eps*x)`, with its kernel-derived coefficient recurrence.
Lean proves:

- `arithmeticKernelReadout_root`: the image of `rootVector r` is exactly that germ.
- `arithmeticKernelReadout_normalized` and `arithmeticKernelReadout_ne_zero`:
  its constant coefficient is one, so every individual root has nonzero readout.
- `arithmeticKernelReadout_unique`: the normalized response equation uniquely
  identifies this image, using the companion's all-orders uniqueness theorem.
- `arithmeticKernelReadout_intertwines`: `C_kernel * J = J * C_arithmetic`
  on the whole finite arithmetic core, for the actual differential expression.
- `arithmeticKernelReadout_scale_character`: the image retains the existing
  arithmetic root-scale character.

No freely chosen node assignment or root-retention premise enters these results.
They identify a kernel-derived formal response, not an element of an already
constructed exact reproducing-state domain. Global injectivity, a native norm,
and a pair-valued `T_K` closure event are not inferred from this algebraic map.
The existing RH endpoint is unchanged and remains conditional.

`RootScalarClosure.lean` computes the existing reciprocal packet
character and its conjugate acting on this same response. The result is
`denominatorResidual b r.val` times the response. Its proved constant
coefficient of one gives `reciprocalRootResponse_return_iff`: unchanged
quadratic return is equivalent to residual one, with no chosen nodes or
Gram matrix. `riemannHypothesis_of_reciprocal_root_response` passes that exact
equality to the existing scalar RH endpoint. The equality under the full
`T_K` action is still an input, not supplied by this coefficient calculation.

The direct geometric specialization is also calculated in that file:
`compactReciprocalProbe` is the affine action of the existing packet on
`[0:1:1]`, and `compactReciprocalProbe_kernel` evaluates the actual signed
kernel there as `(1 + exp ((1 - 2*s.re)*t))^3`. The scalar exponential jet is
proved to all orders. The first kernel derivative at zero is
`12*(1 - 2*s.re)`, so its stationarity is exactly the critical-line condition.
`riemannHypothesis_of_compact_kernel_response` records the conditional
application. The detailed derivation in `arithmetic-kernel-return.md`
distinguishes this moving-probe derivative from the maintained-kernel defect.

The file now imports the original `Drk.ExactClosedState` definition.
`compactClosure_kernel_component` and `compactClosure_operator_kernel`
identify its returned kernel and its kernel-closure action with the same
`signedKernel 1`. `compactClosure_arithmetic_probe` rewrites that returned
kernel onto the existing arithmetic-probe calculation, without a new
root-preservation premise. These results take an original exact closure
witness; they do not construct one from an arithmetic zero.

For a family of such witnesses, the derivative at fixed arguments is zero,
and the returned-minus-original kernel defect is zero even at moving
arguments. However, the moving-probe derivative itself remains
`12*(1 - 2*s.re)`. Lean checks this distinction explicitly. Exact return of a
kernel function does not automatically make its values constant under a
specified coordinate action.

## Induced Packet Action

`kernelPacketGenerator` is the restriction of `kernelScaleGenerator` to the
range of the injective jet readout J. Its invariance follows from the existing
response equation. `arithmeticKernelJetEquiv` identifies the finite arithmetic
core with that range, and `arithmeticScaleGenerator_eq_kernel_restriction` proves

\[
D_{\rm packet}=J^{-1}\bigl(D_K|_{\operatorname{range}J}\bigr)J.
\]

This equality has no action-identification premise. The explicit arithmetic
generator is the same response generator in packet coordinates, not a second
operator awaiting admission. `arithmeticScaleGenerator_unique` proves its
uniqueness under the faithful readout. `arithmeticKernelJetReadout_scale_action`
also identifies the full finite-packet scale action with the linear extension
of the derived kernel-response orbits, not only its infinitesimal generator.
This concerns the formal response
generator; it does not replace the original pair-valued `T_K` with that generator.

## Supplementary Transport

This optional module is preserved separately from the active scalar route.
Its hypotheses are not additional requirements on that route.

`KernelCoreTransport.lean` formalizes the Gram-form and core-rigidity steps
of `prop:transport` and `thm:corerigidity` in
[the manuscript](../tex/main-grassroots-drk-spectral-closure.tex):

- `kernel_section_pairing_of_global_transport` derives section-pairing
  preservation from the represented global kernel covariance, retaining both
  endpoint factors.
- `kernel_transport_pairing_on_span`, `kernel_transport_norm_on_core`, and
  `kernel_transport_pairing_on_core` extend it to finite packets and the closed
  section span, using the existing native inner product and continuity.
- `kernel_response_derivative_mem_core` and `kernel_response_jets_mem_core`
  derive membership of complex-parameter response derivatives in the same
  closed carrier from membership of their original curves. The derivatives
  are native norm derivatives, not merely formal power-series coefficients.
- `kernel_transport_response_jets` propagates section transport through every
  such response derivative by the chain rule and uniqueness of derivatives.
- `kernel_response_core_rigidity` proves equality on the closed span of all
  response iterates from equality on sections and commutation with the same
  response generator.
- `arithmetic_readout_pairing_of_kernel_transport` and its norm counterpart
  substitute the proved arithmetic scale-action identity into a native readout.
  They derive packet Gram preservation; it is not another arithmetic premise.

`riemannHypothesis_of_native_kernel_transport` gives the resulting conditional
confinement theorem without full pair-valued `T_K` closure or an independently
assumed arithmetic isometry. Its native data remain explicit: section transport
(`hkernel`), readout membership in the closed section span (`hcore`), compatibility
of the native transport with the response orbits (`hresponse`), and faithfulness
of the composite readout (`hfaithful`). The module does not construct these
native data from the formal recurrence, nor replace them with axioms. In
particular, it does not infer a global kernel pullback identity just from a
returned kernel component. The metric and measure portions of `prop:transport`
are outside this module.

## Separate Coordinate Pullback

The former `arithmeticKernelAction` is renamed `arithmeticCoordinatePullback`.
It applies the homogeneous packet matrix to the kernel's coordinate arguments,
including both endpoint factors. This is not the induced response action above.
Their product
is proved to be one for this packet. `arithmeticCoordinatePullback_signedKernel`
calculates the full transformed function, with reciprocal coefficients
`exp ((1 - 2*s.re)*(-t))` and `exp ((1 - 2*s.re)*t)` in its two coordinates.
On the critical line the same action preserves either signed kernel formula;
at nonzero scale, preserving the compact kernel also forces that line.

The coordinate-pullback comparison uses `compactClosure_operator_kernel` from the
original DRK definition. It needs identification of this pullback with the
closure action **on K only**, not equality on arbitrary functions and not
an independent readout condition. `compactClosure_coordinate_pullback_forces_line`
consumes an original exact-closure witness for this calculated action directly.

`riemannHypothesis_of_coordinate_pullback_closure` is the conditional endpoint
using those witnesses at covered arithmetic roots. Their existence is still
an input for this separate construction. The already-proved induced packet
action identity is not this coordinate-pullback closure assertion. No new
closure class, root-admission field, or axiom is introduced.

The coordinate-pullback identification is checked against that original
closure witness. `arithmeticCoordinatePullback_closure_probe_defect` computes its
fixed-probe discrepancy as `(1 + exp ((1 - 2*s.re)*t))^3 - 8`, with endpoint
factors retained. `arithmeticCoordinatePullback_eq_closure_iff` proves
`A_s,t K = C K` if and only if `s.re = 1/2` when `t` is nonzero.
`coordinate_pullback_identification_iff_RH` then proves that the endpoint's
precise `hpullback` hypothesis, restricted to actual zeta roots, is equivalent
to RH. This audits the separate pullback route, not a remaining condition on
the induced response-generator identity.

## Recursive Return

`compactClosure_kernel_recursion` proves `C^[n] K = K` from the existing
kernel-closure witness, for every n. `compactClosure_construction_recursion`
then proves `G (C^[n] K) = G K` for any specified construction G.

The coordinate pullback's own feedback is also computed, rather than assumed:
its nth iterate evaluates at the compact probe as
`(1 + arithmeticScaleReturn s t ^ n)^3`. For positive n and nonzero t,
`arithmeticCoordinatePullback_recursive_return_iff` proves that return to K is
equivalent to `s.re = 1/2`. These are recursion identities, not new rootwise
assumptions or an unconditional RH endpoint.

Recertification is now constructed, not an additional premise.
`compactClosure_reuse` retains the original certificate's state and pair-valued
transform whenever another kernel action agrees on K. The output equality is
checked by `compactClosure_reuse_output`. `compactClosure_iterated_certificate`
uses this to certify every iterate from the first event, and
`compactClosure_first_iff_all_iterations` proves the equivalence of first
certification and certification of all finite iterates.

`compactClosure_regenerated_certificate` also handles an operator constructed
from K: regenerating it from the recursively returned K reuses the first
certificate by equality transport. It requires no new proof at each stage.
This lemma accepts the specified constructor; it does not manufacture an
arithmetic constructor that ignores its kernel argument.

`riemannHypothesis_of_identified_coordinate_pullback` wires a single original
closure certificate through the first on-K coordinate-pullback identification
to the existing endpoint. That first identification remains explicit in
`hpullback`. The earlier `hclosed` input was always the first certificate per
arithmetic root, not one certificate per iteration.

The source audit still distinguishes a fixed kernel from a stationary
produced state. That distinction is not an additional recertification
obligation for a first-certified kernel action; the previous explanation
overstated its relevance to the kernel proof.

## Direct Scale Jet

`AlgebraicClosure.lean` now constructs a root-independent first-order
realization of the existing quadratic scale relation. On a pair (f,g) of
response and first-scale-derivative germs it sets

\[
D(f,g)=\bigl(g,(\mathcal C_Kf+f)/4\bigr).
\]

`kernelScaleGenerator_square` proves that `4 D^2 - I` is the already
constructed kernel Casimir on both components. No coordinate pullback or
conjugation enters this construction. `kernelScaleRate_iff` derives the two
rates `s - 1/2` and `-(s - 1/2)` from its band equation.

In the existing boundary-calculus manuscript this pair is `(P h, P h')`:
the kernel-built integral P satisfies `C_K P = P (4 d^2/dt^2 - I)`, which
gives `D (P h, P h') = (P h', P h'')`. The full boundary-integral identity
is retained as the source derivation; the new Lean proofs concern the
resulting formal-jet operator, its ODE, and its arithmetic readout.

The scalar response is identical at s and 1-s. `kernelScaleJet` retains its
first scale datum, `(Phi_s, (s-1/2) Phi_s)`, to select the s branch.
`kernelScaleJet_eigen` proves its generator equation; `kernelScaleJet_eq_iff`
shows that these full jets distinguish the parameters. The first derivative
is branch-selecting initial data, not uniquely determined by the scalar germ.
`kernelScaleJet_unique` identifies the full jet from its normalized first-order
equation. `arithmeticKernelJetReadout_root_iff` connects this characterization
directly to the existing arithmetic root readout: no separate equality between
the normalized eigenresponse and that readout needs to be assumed. The existing
generator-intertwining proof now uses this characterization, feeding the
finite recursive-response theorem.

`kernelScaleBand_unique` solves the two-component band initial-value problem
by an integrating factor. The exponential `exp ((s-1/2)t)` is its unique
solution with that first-jet datum. `kernelScaleOrbit_coefficient_ode` checks
the resulting orbit at every formal coefficient.

`arithmeticKernelJetReadout_intertwines` proves generator intertwining on the
whole finite arithmetic core. Its first component equals the original
readout, and `arithmeticKernelJetReadout_scale` matches the derived root orbit
with the existing arithmetic action. `arithmeticKernelJetReadout_injective`
proves that no nonzero finite root combination is lost: the jets are
eigenvectors of one generator with distinct eigenvalues.
`arithmeticKernelJetReadout_recursive_response` propagates this same
identification to every finite iterate: `D^[n] (J u) = J (G^[n] u)`.
Here `J` is the jet readout and `G` is `arithmeticScaleGenerator`.
`kernelScaleJet_recursive_response` computes each root's iterate as
`(s - 1/2)^n` times its initial jet. Both are inductive consequences of the
proved one-step equations, with no new closure or covariance hypothesis.
`arithmeticPacketFrame_from_response_jet`
then identifies the full reciprocal determinant-one packet from the orbit's
normalized coefficient. These results take no new covariance premise.

This is a formal first-order realization, not yet an identification with the
state derivative `D_u T_K` on the generated arithmetic-root responses. Only
agreement on those responses is needed, not equality on arbitrary states.
It neither chooses a native Hilbert norm nor proves exact pair-valued closure
of its arithmetic-root orbits. The RH endpoint is unchanged.
The detailed derivation and the source normalization are in
`arithmetic-kernel-return.md`.

## Separate Coordinate Transport

The existing arithmetic pullback A is now proved invertible by reversing its
logarithmic scale. This allows the original kernel-component closure C to be
expressed in arithmetic coordinates by the actual conjugation

\[
C^A=A\circ C\circ A^{-1},\qquad K^A=AK.
\]

`arithmeticConjugatedClosure_intertwines` proves `C^A (A F) = A (C F)`
for every kernel function F, and `arithmeticConjugatedClosure_iterates`
proves the same identity for every finite iterate. There is no critical-line
or additional covariance hypothesis in these identities.

`arithmeticTransportedClosure` constructs the full original
`Drk.ExactClosedState` in these coordinates from the existing witness. It
transports the kernel component of the pair-valued state transform, retaining
the input and output state labels. `arithmeticTransportedClosure_return`
proves that applying the inverse coordinate change to its returned kernel
gives K exactly. No fresh certificate is assumed.

This establishes fixed-point preservation under coordinate conjugation. It
does not identify the pullback A itself with C. At a nonzero scale,
`arithmeticTransportedClosure_same_kernel_iff` proves that the returned
coordinate expression AK equals the original expression K exactly when
`s.re = 1/2`. Thus a change of coordinates and an active symmetry preserving
the original kernel expression are distinct statements. These proofs concern
the compact affine formula and do not assert noncompact ball admission or
identify the arithmetic root model with native compact transport.

## Formal Boundary

The earlier covariance endpoint is `riemannHypothesis_of_arithmetic_covariance`.
It no longer takes arbitrary `X`, `D`, arithmetic action, zero coverage,
root characters, or spectral compatibility as inputs. For one nonzero
logarithmic scale `t`, it takes a single linear readout `R` and linear
isometry `U` on one fixed compact normed space, with just:

- `hcovariance`: `R.comp (rootScale t) = U.toLinearMap.comp R`.
- `hreadout`: `R (rootVector r)` is nonzero for every arithmetic root `r`.

The graph version accepts the earlier `J`, `P`, `W` identities and derives
this covariance with `R = P.comp J`. The direct endpoint needs no extra
graph type, global injectivity, or infinite-dimensional norm equivalence.

What has not been instantiated is the native DRK compact readout and its
isometric action satisfying these two properties. The arithmetic core is
constructed from the scalar zero set; its construction alone does not show
it is a kernel-generated compact carrier. Neither the Gaussian-ideal trace
identity nor its geometric determinant realization is newly proved here.
The use of Mathlib's actual analytic functions does prove arithmetic zero
coverage. The totalized product is not asserted to give the filled-in
entire completion at `0` or `1`. `radialAxis` remains a set, not an
unbounded operator construction.

This is a checked conditional implication, not an unconditional Lean proof
of RH. All proofs are complete terms: there are no `sorry` proofs or added
axioms. The printed dependencies are only `propext`, `Classical.choice`,
and `Quot.sound`.

## Earlier Closure And Response Derivations

The generator-to-Casimir argument is now formalized in the same Lean file.
It uses `C = 4 D^2 - I`, equivalent to `-I - 4 H^2` with `D = i H` in
the earlier manuscript's `eq:bridgeidentity` normalization.

- `generator_skew_of_isometric_orbit` differentiates
  `<U(t)x,U(t)y> = <x,y>` at zero. It proves skew symmetry of the actual
  derivative `D`; it does not assume a separate Casimir closure law.
- `casimirOfGenerator_hermitian` proves Hermitian symmetry of `4 D^2 - I`
  from that skew generator on the same core and in the same inner product.
- `root_character_derivative` calculates the derivative of the root orbit.
- `native_casimir_response_of_scale_covariance` differentiates covariance
  on the constructed arithmetic root vector, then proves
  `C(R e_r) = 4 r(r-1) * R e_r` with the original complex eigenvalue.
  No boundedness of `R` on a larger source space is required.
- `closure_and_response_of_shared_orbit` supplies both the Hermitian
  diagonal and the identified Casimir response from one differentiable
  isometric orbit. These consequences are proved, not added as axioms.

The input `U` is a single isometric action on the native inner-product
core, with value identity and derivative `D` at zero. Identifying its root
orbit with the arithmetic one is still explicit in `horbit` or
`hcovariance`; the new lemmas do not silently assume that identification
has been constructed for the DRK readout. They formalize the earlier
implications and can discharge the corresponding endpoint hypotheses
once that native realization is supplied. The original endpoint is kept
unchanged rather than disguising the remaining identification in a new
definition of closure.

## Concrete Readout Checks

The September 10 continuation tests the scalar compact readout and the
reciprocal fiber explicitly, without changing the arithmetic endpoint.

`compactCartan` is the action `(z1,z2) -> (exp(it)z1,exp(-it)z2)`.
Its homogeneous matrix has determinant one. It preserves `chartOverlap`,
both signed kernel formulas, and `chartRadius`. Thus it fixes every scalar
radial germ. `kernelSectionReadout` sends each arithmetic basis vector to an
actual compact kernel section, whose value at the origin is one.

`kernelSectionReadout_no_half_period_covariance` proves that this literal
coefficient-one scalar readout cannot intertwine the arithmetic action at
`t = pi/gamma` for a root `1/2 + i*gamma`, `gamma != 0`: the arithmetic
character is minus one, whereas the compact pullback fixes the origin.
This is not a numerical assertion about a chosen zero, nor a no-go theorem
for augmented response carriers or an action on the reciprocal fiber.

For that fiber, put `z = (s - 1/2)t`. The explicit homogeneous matrix is
`D = diag(exp(z), exp(-z), 1)`. Lean proves:

- `reciprocalFrame_det_one`: `det D = 1` for every complex `s` and real `t`.
- `reciprocalFrame_positive_iff`: for nonzero `t`, `D* D = I` is equivalent
  to `Re(s) = 1/2`, where `D*` is conjugate transpose.
- `reciprocalDefect_eq_square`: the positive-norm defect
  `|exp(z)|^2 + |exp(-z)|^2 - 2` equals `(|exp(z)| - |exp(-z)|)^2`.
- `reciprocalDefect_zero_iff`: this nonnegative defect vanishes exactly on
  the critical line at nonzero scale.
- `reciprocalFrame_simultaneous_iff`: determinant one AND the positive
  Gram equation, imposed simultaneously, are equivalent to that same line.

This closes the local simultaneous-constraint calculation. It does not
prove that `arithmeticXi s = 0` implies native admission to the positive
Gram equation or zero defect. The determinant-one example at `s = 3/4+i`
is only a counterexample to determinant one implying norm preservation;
the file does not claim this parameter is a zeta zero or an admitted DRK state.

## Algebraic Manuscript Integration

`AlgebraicClosure.lean` imports `SpectralCompatibility.lean` and extracts
three calculations from `algebraic/compact-dual-invariants/tex/main.tex`.
It does not alter the earlier manuscripts or add carrier interfaces.

- **Denominator residual nodes** (source lines 8683 onward): the correction
  is `gamma(b) = b^(-1)` and the residual is the actual complex-power norm
  `norm((b : C)^(-s))^2 / gamma(b)`. Lean derives
  `b^(1 - 2 Re(s))`, multiplicativity for positive norm values, and the
  residual-one/critical-line equivalence. It also proves the all-denominator
  version and equivalence with the existing Casimir spectral criterion.
- **Signed radial Casimir bridge** (source lines 2056 onward): Lean checks
  both coordinate derivatives, the signed two-jet substitution in
  `C_eps = -eps L_eps`, and the band response from the Gauss differential
  equation. The first band is checked directly. Substituting
  `ell = 2s - 2` gives exactly the existing `casimir s = 4s(s-1)`.
- **Finite Hermitian kernel operators** (source lines 7105 onward): the
  Gram matrix generated by actual vectors is Hermitian, and a Hermitian
  matrix acts symmetrically on positive Euclidean space. Its response
  diagonal is real. A nonzero packet with the identified arithmetic
  Casimir diagonal therefore confines a nonreal root.

The signed radial results are local differential-expression calculations.
They do not construct all hypergeometric bands or prove that an analytically
continued root response belongs to a self-adjoint compact operator domain.
The finite matrix operator is not identified with that radial differential
operator by these lemmas.

The new endpoint `riemannHypothesis_of_denominator_residual` reuses proved
arithmetic coverage and asks only for residual one at the zeta roots, for a
single fixed positive norm value different from one. It does not require
closure at zeros contributed solely by the companion L-factor. Its
`hclosed` premise is the still-unproved zero-to-closed-residual implication.
The normalization `gamma(b) = b^(-1)` is the source's definition; its native
kernel origin is not supplied by naming it a Gram correction. This endpoint
is an additional conditional route, not an unconditional RH proof.

## Exact Signed-Kernel Reproduction

[exact-kernel-reproduction.md](exact-kernel-reproduction.md) corrects the
operator/measure selection in the earlier cutoff test. The current manuscript
uses the single signed kernel `K_eps = (1 + eps <z,w>)^(3 eps)` with its exact
reproducing measures. Their radial moments cancel the angular composition
factors exactly on both evaluations. There is no kernel reproduction mismatch
and no additional inverse operator is required. The noncompact moment
`2/(m+2)` is the very factor missing from the earlier cutoff calculation.

`ExactKernelReproduction.lean` is the active third file. It contains:

- One signed kernel, with the earlier compact and noncompact formulas proved
  equal to its `+1` and `-1` evaluations.
- The actual integral `angularMoment m = integral(0..1, t^m)` and its value
  `1/(m+1)`.
- The actual noncompact radial integral `integral(0..1, 2*x^(m+1))` and its
  value `2/(m+2)` for every nonnegative degree.
- The actual compact improper integral
  `integral(x>0, 20*x^(m+1)/(1+x)^6)`, for `m : Fin 4`. Its four values
  are proved using explicit primitives and their limits at infinity. Neither
  the values nor integrability are supplied as assumptions.
- Exact reproduction of every noncompact coefficient and all four compact
  coefficients using those angular and radial integrals.
- Reconstruction of the noncompact kernel by a convergent `HasSum` theorem,
  and of the compact kernel by its full finite sum. No inverse correction is
  inserted into either return.

These are the angularly reduced reproduction formulas. The identification of
the C2 measure integral with this reduction, including spherical orthogonality,
is derived in the note but not formalized in Lean. The file does not assert
that a nonholomorphic radial germ is a holomorphic reproducing section, and
does not supply arithmetic-root admission to the pair-valued closure action.

The old test is preserved in `archive/ClosureIntegral.lean`, outside the active
imports and check script. Its interpretation as a DRK reproduction defect is
withdrawn. The accompanying `closure-integral-calculation.md` and numerical
script concern only that different archived weight. No dependency pins or
source manuscripts were changed.

## Arithmetic Coefficient Identification

`ArithmeticKernelReturn.lean` uses the full source packet
`W = diag(chi, conjugate(chi)^(-1), conjugate(chi)/chi)`, with
`chi = exp((s-1/2)t)`. It proves determinant one and agreement of the first
entry with the already constructed arithmetic root character.

For any Gram matrix, the reciprocal diagonal of `W* G W` equals
`denominatorResidual b s * G(1,1)` at `t = log b`. For a Gram matrix built
from actual signed-kernel sections, the diagonal is provably nonzero, so
the normalized Gram return is exactly `denominatorResidual`. The ratio is
calculated from the kernel and matrix product, not defined to be the residual.

The unchanged-diagonal condition is proved equivalent to the existing
residual-one condition. The conditional endpoint reuses proved arithmetic
coverage and `riemannHypothesis_of_denominator_residual`. It needs only this
one diagonal at zeta roots for one fixed positive norm different from one;
it does not require a full matrix or global operator identity.

This does not prove rootwise diagonal preservation. Kernel reproduction and
preservation under the proposed arithmetic packet action are distinct equations.
The new `hreturn` records the same unproved scalar input, not a stronger
condition and not a discharged hypothesis. Node assignments in the conditional
kernel-section endpoint are not asserted to realize all native analytic root
readouts. See [arithmetic-kernel-return.md](arithmetic-kernel-return.md) for
the exact source-to-Lean correspondence and scope.

`denominator_residual_at_zeta_roots_iff_RH` proves that the existing rootwise,
one-scale scalar input is exactly equivalent to RH. It is not stronger than
the requested conclusion, but it has not been discharged. The established
closure-to-unit-coefficient implication is retained. The remaining task is
to supply its premise for the arithmetic packet using the same kernel-derived
readout; no global Gram construction is required. An off-domain test parameter
does not refute that necessary closure condition.

## Run

From the FPL repository root:

```sh
sh papers/riemann-hypothesis/spectral-compatibility-proof/check.sh
```

The script compiles `SpectralCompatibility.lean`, the existing companion
`../root-packet-proof/lean/KernelRootConstruction.lean`, `AlgebraicClosure.lean`,
`ExactKernelReproduction.lean`, and `RootScalarClosure.lean` into a fresh
temporary import directory, then checks `ArithmeticKernelReturn.lean`.
Warnings are treated as errors and axiom audits are printed for all six
checked source files. The temporary imports are removed on exit.
It can also be invoked by its absolute path from another working directory.
To check the preserved supplementary transport module as well, use:

```sh
sh papers/riemann-hypothesis/spectral-compatibility-proof/check.sh --with-transport
```

The script prints an axiom audit for the signed reproduction results as well
as the existing spectral and algebraic endpoints.
The complete check, including the reused companion, passed with warnings treated as errors,
with only `propext`, `Classical.choice`, and `Quot.sound` in the printed
dependencies. There are no added axioms or unfinished proofs. The arithmetic
closure endpoint remains conditional on the explicitly stated `hreturn`.

The original spectral and resolvent formulations remain available. The new
covariance route supplies their spectral-inclusion premise from the earlier
action identities; no project-specific axioms or interfaces were introduced.
