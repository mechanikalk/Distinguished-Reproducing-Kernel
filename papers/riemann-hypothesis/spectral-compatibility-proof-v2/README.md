# Spectral Compatibility Proof

## Scale-Orbit Closure and the Nyman–Beurling Family

Three modules carry the scale-variable route, in which zeta enters through a
lattice count in the Mellin variable and the closure condition is density of
a scale orbit rather than an eigenvector.

- [ScaleOrbitClosure.lean](ScaleOrbitClosure.lean). The log-scale carrier
  `L²(ℝ)` with its unitary shift group (`logScaleShift`), and the unit-interval
  carrier `L²(0,1)`. The off-line direction `x ↦ conj(x^(ρ-1))` is
  square-integrable iff `Re ρ > 1/2` (`offLineDirection_memLp_iff`); pairing
  with it is the Mellin transform at `ρ` (`inner_offLineVector`). A nonzero
  vector orthogonal to a family obstructs exact closure of its span
  (`closure_span_ne_top_of_orthogonal`). `riemannHypothesis_of_scale_orbit_dense`
  consumes density of any family whose Mellin transforms vanish at zeta zeros
  in the right half of the strip (`MellinVanishing`), using the functional
  equation for the left half.
- [FractionalPartMellin.lean](FractionalPartMellin.lean). The tail integral
  `∫₁^∞ {t} t^{-s-1} dt` as a Mellin transform, Abel summation
  `ζ(s) = s ∫₁^∞ ⌊t⌋ t^{-s-1} dt` for `Re s > 1`
  (`riemannZeta_eq_floor_integral`), and analytic continuation of
  `∫₁^∞ {t} t^{-s-1} dt = 1/(s-1) - ζ(s)/s` to `Re s > 0`, `s ≠ 1`
  (`fractTailIntegral_eq_of_re_pos`) by the identity theorem on the half-plane.
- [NymanBeurlingFamily.lean](NymanBeurlingFamily.lean). The functions
  `ρ_θ(x) = {θ/x} - θ{1/x}` on `(0,1)` (`nymanBeurling_eq`), built from three
  bounded pieces whose Mellin transforms come from inversion and dilation of the
  tail. `mellin_nymanBeurling` proves `-(θ^s - θ) ζ(s)/s` in the strip, so
  `nymanBeurlingFamily_mellinVanishing` discharges the `MellinVanishing` input.
  `riemannHypothesis_of_nymanBeurling_dense` is then unconditional on the
  single hypothesis that the closed span of the family is the whole carrier.

- [ScaleSemigroup.lean](ScaleSemigroup.lean). The fixed-point law at the level
  of the closed state. `ExactScaleClosure` is density of the full family's span;
  `ExactScaleClosureNat` is the Báez-Duarte form for the integer points `1/n`,
  namely that the constant section lies in the closed span, and either implies
  RH (`riemannHypothesis_of_exactScaleClosureNat`). The dilation semigroup acts
  on the orbit by `ρ_{θ/m} = D_m ρ_θ + θ ρ_{1/m}` (`nymanBeurling_div_nat`,
  `nymanBeurling_inv_mul`), so the prime members generate every member. Finite
  combinations have Mellin transform a Dirichlet polynomial with its value at
  `1` subtracted, times `ζ(s)/s` (`mellin_natCombination`). The Euler product
  enters through Möbius inversion (`riemannZeta_mul_moebius`,
  `moebius_dirichletPolynomial_tendsto`), and the constant section is the
  Mellin-side `1/s` (`mellin_constant_unit`), the target the Möbius
  combinations approach where the Euler product converges. The integer members
  are step functions of the scale count, `ρ_{1/k}(x) = {⌊1/x⌋/k}`
  (`nymanBeurling_natScale_step`), so the family's Gram matrix is the explicit
  arithmetic series `Σ_n {n/j}{n/k}/(n(n+1))` and the Báez-Duarte distance
  `d_N² = 1 - bᵀG_N⁻¹b` is computable; `check_baez_duarte.py` evaluates it.

- [MellinPlancherel.lean](MellinPlancherel.lean). The Mellin–Plancherel
  isometry. The half-density lift `x = e^{-y}` carries `L²(0,1)` into `L²(ℝ)`
  preserving inner products (`inner_logScaleLift`); Mathlib's `L²`
  Fourier–Plancherel isometry then gives `mellinPlancherel_inner`. For
  integrable lifts the abstract `L²` transform is the classical integral
  (`fourier_toLp_eq_of_integrable`, through the tempered-distribution layer),
  which is the Mellin transform on `Re s = 1/2` (`fourier_logScaleLift_eq_mellin`).
  `mellinPlancherel_inner_of_bounded` is Parseval on the critical line for
  bounded scale sections.
- [ZetaGrowth.lean](ZetaGrowth.lean). `|ζ(s)| ≤ |s|(1/|s-1| + 1/Re s)` on
  `Re s > 0` from the tail identity (`norm_riemannZeta_le`).
- [ZetaInverseGrowth.lean](ZetaInverseGrowth.lean). A holomorphic logarithm
  on a disk for a nonvanishing function (`exists_log_of_ball`, from Mathlib's
  primitives), Borel–Carathéodory for `1/f` (`norm_inv_le_of_log`), RH giving
  nonvanishing right of the line (`riemannZeta_ne_zero_of_rh`), the Möbius
  lower bound `|ζ| ≥ 6/π²` on `Re s = 2`, and the assembled polynomial bound
  `|1/ζ(s)| ≤ (π²/6)((2π²/3)(|Im s|+4))^{(3-4δ)/δ}` on `1/2+2δ ≤ Re s ≤ 2`,
  `|Im s| ≥ 2`, under RH (`inv_riemannZeta_polynomial_bound`). The `|t|^ε`
  refinement (Hadamard three circles) and the Perron contour shift are
  formalized in the modules below; the critical-line mean-square estimate is not.
- [BaezDuarteApproximant.lean](BaezDuarteApproximant.lean). The smoothed
  Möbius approximants `-Σ μ(n)(1 - log n/log N) ρ_{1/n}` (the sign is forced by
  `Σ_n μ(n) ρ_{1/n} = -1` on `(0,1)`), their Mellin transforms
  (`mellin_baezDuarteApproximant`), and the target `BaezDuarteEstimate`:
  convergence to the constant section in the carrier norm. That Prop is
  stated here; `BaezDuarteReduction`/`BaezDuarteClosure` reduce it to the
  critical-line estimate and show it implies RH.
- [PerronKernel.lean](PerronKernel.lean). The Perron kernel identity
  `∫ x^{c+2πit}/(c+2πit)² dt = log⁺ x` (`perron_kernel_integral`), proved as
  Fourier inversion for the profile `max(u,0)e^{-cu}`, whose transform is
  `1/(c+2πit)²` (`fourier_perronProfile`).
- [PerronMoebius.lean](PerronMoebius.lean). Perron's formula for the smoothed
  Möbius sums on the line of absolute convergence: for `Re s + c > 1`,
  `Σ μ(n) n^{-s} log⁺(N/n) = ∫ ζ(s+c+2πit)⁻¹ N^{c+2πit}/(c+2πit)² dt`
  (`perron_moebius_inv_zeta`), and in finite form
  `log N · Σ_{n≤N} μ(n)(1 - log n/log N) n^{-s}` equals that integral
  (`perron_smoothed_moebius`). The contour shift to `Re(s+w) = 1/2+δ`, where
  the growth bounds on `1/ζ` enter, is the remaining Perron step.
- [PerronShiftCriterion.lean](PerronShiftCriterion.lean). Higher-order
  smoothing `(1 - log n/log N)^k` has kernel `N^w/w^{k+1}`. Under a polynomial
  bound of exponent `A` on `1/ζ` along the shifted line, the integrand is
  integrable exactly when `A < k` (`integrable_shifted_perron_of_polynomial_bound`).
  So the polynomial bound of `ZetaInverseGrowth.lean` suffices for the contour
  shift once `k > (3-4δ)/δ`. It does not rescue the `L²` estimate on the
  critical line: that estimate integrates `|ζ(1/2+it)|² |1/ζ(1/2+δ+it)|² / |s|²`,
  and with `|1/ζ| ≪ |t|^A` the mean square of `ζ` forces `A < 1/2`, which no
  Borel–Carathéodory exponent can reach. Numerically
  (`check_baez_duarte_smoothing.py`) the smoothed approximants get worse with
  `k`: `‖1 - f_N‖² log N` at `N = 1000` is `0.24, 0.68, 1.22, 1.78` for
  `k = 1, 2, 3, 4`, against the optimal `0.045`.
- [ThreeCircles.lean](ThreeCircles.lean). Hadamard's three-circle theorem,
  transported from Mathlib's three-lines theorem through the exponential map
  (`three_circles`); a holomorphic logarithm normalised to the principal value
  at the centre; Borel–Carathéodory for the logarithm itself; and the
  Dirichlet-series bound `|ζ(w)| ≤ ζ(Re w)` for `Re w > 1`.
- [ZetaEpsilonBound.lean](ZetaEpsilonBound.lean). The `t^ε` bound under RH.
  Three circles centred at `2 + it`: the inner disk of radius `1/2` lies in
  `Re s ≥ 3/2`, where `|log ζ|` is bounded by a constant; the outer disk of
  radius `3/2 - 3δ/2` lies in `Re s > 1/2 + δ`, where it is `O(log t)` by
  Borel–Carathéodory. Interpolation gives `|log ζ(s)| ≤ K (log(|Im s|+4))^θ`
  with `θ < 1` (`inv_riemannZeta_le_exp_log_rpow`), hence for every `ε > 0`
  `|1/ζ(s)| ≤ C_ε (|Im s| + 4)^ε` on `1/2 + 2δ ≤ Re s ≤ 2`, `|Im s| ≥ 2`
  (`inv_riemannZeta_eps_bound`). This is the growth input the Báez-Duarte
  `L²` estimate consumes; with it the `A < 1/2` obstruction above is removed.
- [PerronContourShift.lean](PerronContourShift.lean). The contour shift.
  `zetaInvClean` is `1/ζ` with Mathlib's junk value at `1` replaced by the true
  limit `0`; under RH it is holomorphic on `Re z > 1/2`
  (`differentiableOn_zetaInvClean`, removable singularity via
  `riemannZeta_residue_one`). `vertical_line_integral_shift` is the abstract
  strip lemma: holomorphic on a closed vertical strip, integrable on both
  boundary lines, uniformly small on far horizontal segments ⟹ equal line
  integrals (rectangle Cauchy theorem plus `T → ∞`). Applied to the Perron
  integrand `ζ(s+w)⁻¹ N^w / w^{k+1}` with `Re s = 1/2`: the growth bound on
  the strip `δ ≤ Re w ≤ c` combines `inv_riemannZeta_eps_bound` far from the
  real axis with compactness near it (`zetaInvClean_strip_bound`), and the
  line `Re w = c > 1/2` moves to `Re w = δ` for any `0 < δ < 1/4`
  (`perron_line_shift`). No residue appears because the kernel pole at
  `w = 0` is never crossed. `perron_smoothed_moebius_critical` is the result:
  for `s` on the critical line,
  `log N · Σ_{n≤N} μ(n)(1 − log n/log N) n^{-s} = ∫ ζ(s+w)⁻¹ N^w/w² dt` on
  `Re w = δ`. What remains for Báez-Duarte is the `L²` estimate on the line.
- [MoebiusMeanValue.lean](MoebiusMeanValue.lean). The smoothed Möbius mean
  under RH. The Perron integral at `s = 1` is moved from `Re w = δ` to
  `Re w = −η < 0`, across the point `w = 0` where `1/ζ(1+w) = w + O(w²)` leaves
  a simple pole of residue `1`. No residue theorem is used: the kernel
  `((eN)^w − N^w)/w²` has the same principal part, and its line integrals are
  known exactly on both sides (`perron_kernel_integral` and its mirror
  `perron_kernel_integral_neg`), so the difference is holomorphic across `0`
  and the strip lemma applies. Result: `log N · Σ_{n≤N} μ(n)(1 − log n/log N)/n
  = 1 + O(N^{-η})` (`norm_log_mul_moebiusSmoothedSum_one_sub_one_le`), hence the
  smoothed Möbius mean tends to `0` (`tendsto_moebiusSmoothedSum_one`).
- [BaezDuarteReduction.lean](BaezDuarteReduction.lean). The sign of the target
  is fixed here: on `(0,1)` one has `Σ_n μ(n) ρ_{1/n} = −1`, so the approximant
  of `1` carries the weight `−μ(n)` (`baezDuarteWeight`; the numerics already
  used this sign). Mellin–Plancherel on the line
  (`integral_sq_norm_eq_integral_sq_norm_mellin`) and
  `Mellin(1 − f_N)(s) = (1 − ζ(s)(M_N(s) − M_N(1)))/s` (`mellin_baezDuarteDefect`)
  reduce `BaezDuarteEstimate` to the Möbius mean `M_N(1) → 0` (proved under RH
  above) together with the critical-line estimate `BaezDuarteLineEstimate`:
  `∫ |1 − ζ(s_t) M_N(s_t)|²/|s_t|² dt → 0`. The splitting uses that `ζ(s)/s` is
  square integrable on the line, which follows from
  `ζ(s)/s = 1/(s−1) − Mellin({1/x})` and Plancherel for the bounded section
  `{1/x}` (`memLp_zeta_div_criticalLine`). Endpoint:
  `baezDuarteEstimate_of_rh_of_line`.
- [BaezDuarteClosure.lean](BaezDuarteClosure.lean). The approximants are finite
  combinations of the integer subfamily, so `BaezDuarteEstimate` puts the
  constant section in the closed span (`exactScaleClosureNat_of_baezDuarteEstimate`)
  and therefore implies RH (`riemannHypothesis_of_baezDuarteEstimate`). The
  chain `RH ∧ BaezDuarteLineEstimate ⟹ BaezDuarteEstimate ⟹ ExactScaleClosureNat ⟹ RH`
  is closed; the single open analytic input is `BaezDuarteLineEstimate`, a
  mean-square statement on the critical line whose classical proof needs
  growth bounds for `1/ζ` that are uniform as `Re s ↓ 1/2` (or a Cramér-type
  mean square for `ψ(x) − x`), beyond the fixed-`δ` bounds available here.

That hypothesis is the classical Nyman–Beurling density condition. The
direction proved here (density implies RH) is the elementary one: an off-line
zero supplies a normalizable free direction of the closed state. The converse
is Beurling's theorem and is not formalized. In the closure frame, the open
statement is exact closure of the dilation orbit of the arithmetic section.
With the semigroup module the Euler product is load-bearing in that statement:
exactness is the claim that the Möbius combinations, whose Dirichlet polynomials
converge to `1/ζ` where the product converges, carry over to the constant
section in the carrier norm on the critical line. That estimate is Báez-Duarte's
theorem and is the one piece not formalized.

## Two-Sided Closure

[TwoSidedClosure.lean](TwoSidedClosure.lean) repairs the recursion below. The
joint step in `RootScalarClosure.lean` is the identity on every response at the
canonical kernel, so its fixed point holds for every parameter and cannot select
the critical line (`noncompactKernelResponseStep_blind_to_parameter`). The
two-sided step composes the forward scale transport with its **adjoint** for the
coefficientwise Hermitian pairing (`forwardScale_backwardScale_adjoint`), not
with its inverse. The forward/inverse loop closes for all `s`
(`forwardScale_inverse_loop`); the forward/adjoint loop multiplies by the
squared modulus of the scale character (`twoSidedStep_eq`), so

- `twoSidedStep_return_iff`: a nonzero response returns iff `s.re = 1/2` (for
  nonzero scale), and `twoSidedStep_loop_iff` extends this to every nonempty loop;
- `kernel_return_iff_response_return`: transporting the compact kernel by the same
  packet returns it under exactly the same condition, so the joint state
  `(kernel, response)` closes together or not at all (`jointScaleStep_loop_iff`).

The endpoint `riemannHypothesis_of_two_sided_closure` consumes closure of this
loop at the zeta roots. `two_sided_closure_iff_RH` proves that input is RH
itself. The module also records that the `hreturn` and `hstationary` premises of
the earlier endpoints are RH (`reciprocal_hreturn_iff_RH`,
`stationary_premise_iff_RH`). What remains open is unchanged in substance: an
isometric realization of the scale transport, as in
`riemannHypothesis_of_arithmetic_graph_covariance`, which is the only place an
adjoint can be forced rather than defined.

The joint kernel/response recursion is in
[RootScalarClosure.lean](RootScalarClosure.lean). It uses the fixed signed
kernel and the evaluated angular/radial moments, with no independently
supplied response coefficients, closure certificate, or `hreturn`.

## One Joint Recursion

`noncompactKernelResponseStep` updates the kernel coefficients and the
formal response in one step. For input `(k, F)`, it calculates one multiplier
`lambda_m = k_m * angularMoment(m) * noncompactRadialMoment(m)` and returns

\[
\mathcal R(k,F)=
\left((\lambda_m k_m)_m,\ \sum_m\lambda_m [y^m]F\;y^m\right).
\]

For the canonical kernel coefficients, the evaluated moments prove
`lambda_m = 1`. `noncompactKernelResponseStep_first_return` computes both
components, and `arithmeticRoot_joint_recursion` feeds that same returned
pair into every later pass. The root response is the existing
`arithmeticKernelReadout (rootVector r)`; its coefficients are read from it.
They are not independently chosen or related by a supplied equality.

`noncompactKernelResponseStep_coefficient_recursion` proves that the older
coefficient loop is the coefficient readout of this joint loop. The existing
root coefficient theorems now use that identification. No separate first-pass
certificate is required for either the root or its coefficients.

`ArithmeticKernelReturn.lean` now builds `arithmeticPacketFrame` from the
constant coefficient returned by this joint step, rather than reading the
unprocessed jet separately. `arithmeticPacketFrame_from_response_jet` proves
that the original formula is unchanged. More specifically,
`arithmeticPacketFrame_from_joint_root_recursion` identifies all three packet
entries with the one scalar read from the arithmetic root's joint recursion
at every iteration. The reciprocal and determinant entries remain functions
of that scalar, not independently supplied coefficients.

The same operation is tested on the actual `rootScale` response.
`arithmeticRoot_scaled_joint_return` calculates its returned constant
coefficient as `exp((r.val - 1/2)*t)` at every iteration. A separate regression
uses `radialResponse(1/4)` and proves both components return together there
too. That parameter is not asserted to be an arithmetic zero: the check shows
that this joint formal reproduction, by itself, does not select the critical
line. This is still a reduced formal calculation, not a construction of the
whole-state DRK update or a global analytic realization of the radial germ.

### Maintained Pairing Identification

The non-projective exclusion rule is
`Drk.NoFreeParameters.exactness_exclusion` in
`Drk/Papers/NoFreeParameters/Normalization.lean`: it excludes a nonunit
multiplier on the returned kernel. For the joint reduced step,
`arithmeticRoot_joint_pairing_identification` identifies the normalized root's
squared constant coefficient with the maintained kernel reference, in one
returned state and without a pairing premise.

`reciprocalRoot_joint_return_pairings` evaluates the same two readouts after
reciprocal scaling as `(1, denominatorResidual b r.val)` at every iteration.
`reciprocalRoot_joint_pairing_identification_iff` proves exactly when they
coincide. The code does not currently derive that equality for every arithmetic
root. In particular, `noncompactKernelResponseStep_kernel_independent` proves
that the reduced kernel update ignores the response component; the shared
moment multiplier is not a reconstruction of the kernel from that response.
This locates the limitation of the implemented step rather than adding an
axiom identifying the two calculated readouts.

`reciprocalRootResponse_return_iff_joint_pairing` connects the existing
reciprocal-return condition to the scaled and unscaled outputs of that same
recursion. It proves both directions: reciprocal return is equivalent to
equality of the outputs' squared constant coefficients. No pairing-preservation
premise is supplied to prove this equivalence. Applying either direction still
requires establishing its premise; canonical reproduction of each input alone
does not establish equality of the two pairings.

`compactClosure_nonprojective` derives the original `NonProjectiveExact`
property from the existing `ExactClosedState` for the compact kernel. Exact
kernel return and the calculated value `K(0,0) = 1` exclude every scalar return
with scalar different from one. This requires no separate non-projectivity
input. It does not identify the arithmetic packet factor as a scalar on the
maintained kernel.

The actual integral evaluation is now explicit in `KernelGeneratedAction.lean`:
`kernelSectionAction_diagonal_evaluation` proves that applying the section
operator to `K(.,z)` and evaluating
at `z` is exactly the integral of `|K(z,w)|^2`. The scaled version calculates
the factor `|d|^2` on this same integral. Neither identity uses a separately
supplied pairing-preservation premise. This integrated kernel-section quantity
is not the squared constant coefficient of an arbitrary formal root response.
Identifying this integral with `K(z,z)`, and relating the arithmetic response
to this kernel-section calculation, are separate obligations not supplied by
these algebraic integral identities.

### Direct Paired Composition

`kernelSectionStateCandidate` now formalizes the explicit pair-valued candidate
in `no-free-parameters/tex/section-state-candidate.tex`, equation `eq:sec-candidate`:
its first component is the integral composition of K with itself, and its second
is the section projection of the input. Neither component is assigned its
expected return. This candidate has not been established as the full DRK action.

The paired integral is calculated in `kernelSectionAction_paired_composition`:
with `C_K(z,w) = integral K(z,u) K(u,w) dmu(u)`,

\[
\int (cK(z,u))\overline{dK(w,u)}\,d\mu(u)
  =c\overline d\,C_K(z,w).
\]

For the existing arithmetic packet, both scalars come from the same returned
character: `c = exp((rho-1/2)*t)` and `d = 1/conj(c)`. The new arithmetic
composition theorems prove `c*conj(d) = 1` and identify this reciprocal integral
with the candidate's maintained return. Using `d` at both endpoints instead
gives `denominatorResidual(b,rho) * C_K`, where `t = log(b)` and `b > 0`.
The difference from the candidate's maintained return is calculated as
`(1 - denominatorResidual(b,rho)) * C_K`, not assumed to vanish.

This calculates the squared-multiplier reconstruction but does not identify it
with the candidate's maintained return. The new results establish exact
evaluated identities on both signed branches, without another closure premise,
but do not prove arithmetic confinement. The full C2 integral reproduction
remains subject to the formalization limitation stated above.

`arithmeticKernel_joint_closure_iff` now states the joint requirement directly:
at one nonzero diagonal composition and a positive scale `b != 1`, equality of
the reciprocal and self-pairing integrals is equivalent to `Re(rho) = 1/2`.
The forward proof cancels that same evaluated composition; the reverse proof
substitutes the calculated unit multiplier. No full pairing or transport
condition is used. `riemannHypothesis_of_joint_kernel_closure` connects this
equality to the existing RH endpoint. Its rootwise equality hypothesis `hjoint`
and nonzero-evaluation hypothesis `hK` remain explicit. It does not prove that
every arithmetic root satisfies joint closure or change `ArithmeticRoot`.

## Current Scope

[ExactKernelReproduction.lean](ExactKernelReproduction.lean) now distinguishes
two computations:

- Kernel self-composition has coefficients `a_m^2 * moment_m`.
- Section reproduction by a fixed kernel has coefficients
  `K_m * moment_m * f_m`.

The actual moment calculations prove `K_m * moment_m = 1` on every noncompact
degree and every compact degree. Thus `noncompactSectionMomentAction` and
`compactSectionMomentAction` reproduce their input coefficients. Their
definitions calculate this product rather than assign the output to the input.
Regression examples check that an input coefficient of two returns two,
unlike self-composition, which returns four at degree zero.

The core specializes this calculated coefficient action to the existing
arithmetic formal series:

1. `arithmeticRootCoefficients_reproduced` proves all coefficient returns.
2. `arithmeticRootCoefficients_return_one` calculates constant coefficient one.
3. `arithmeticRootCoefficients_recursion` proves every iterated return.
4. `radialResponseCoefficients_reproduced` checks the same result for every
   complex parameter, without an arithmetic-zero or critical-line premise.

This closes formal coefficient reproduction, not arithmetic confinement.
The coefficient action is the angularly reduced section calculation. It does
not identify the radial Casimir variable with a holomorphic coordinate, prove
that the radial germ is an integrable section, or formalize the full C2
integral reduction. In particular, reproducing every coefficient does not
supply a restriction on the complex spectral parameter.

The unsupported insertion has been removed from the canonical return path.
Its historical calculation, `reciprocalRootAction`, and the conditional
`riemannHypothesis_of_reciprocal_root_response` are retained in the existing
[ArithmeticKernelReturn.lean](ArithmeticKernelReturn.lean) diagnostics module,
not redefined to have a different meaning. The packet and its arithmetic
character are unchanged. The old squared-modulus residual is still a correct
calculation of that separately scaled action; it is not a conclusion of
unscaled reproduction.

[KernelGeneratedAction.lean](KernelGeneratedAction.lean) retains the actual
section and density integrals from the current DRK manuscript. Their scaling
theorems locate the inserted multiplier explicitly: `P(d*f) = d*P(f)`.
Neither this refactor nor the coefficient-return theorem asserts
`P(d*f) = P(f)`.

No whole-state evolution, transport interface, new axiom, or unconditional
RH theorem is introduced. The standard check still compiles the preserved
diagnostics as regression coverage. The sections below describe the retained
earlier calculations; the canonical/diagnostic distinction above supersedes
their older presentation as one scalar-return route.

## Actual Radial Section Evaluation

[radial-section-action.md](radial-section-action.md) derives the section
operator on the analytic continuation of the existing radial response,
retaining its variable `y = eps*x/(1+eps*x)`. Angular integration removes
all nonconstant kernel terms. The two outputs are constant affine section
coefficients:

\[
P_-\phi_{-,s}=\frac{\Gamma(1+2s)\Gamma(3-2s)}2\,\mathbf1,
\qquad
P_+\phi_{+,s}=\frac{720}{\Gamma(4+2s)\Gamma(6-2s)}\,\mathbf1.
\]

Their product is `360/((3-lambda)*(8-lambda)*(15-lambda))`, where
`lambda = 4*s*(s-1)`. The note proves convergence in the open strip and
derives each integral. This actual radial operation is not the formal
coefficientwise identity described above.

`RadialSectionChecks.lean` verifies the elementary angular selection and
Casimir polynomial algebra. The full C2 reduction and Gamma integral
evaluations are not yet formalized in Lean. The standard checker includes
this focused module; it can also be run directly:

```sh
lake env lean -DwarningAsError=true papers/riemann-hypothesis/spectral-compatibility-proof/RadialSectionChecks.lean
```

The numerical checks require `mpmath==1.3.0`:

```sh
python3 papers/riemann-hypothesis/spectral-compatibility-proof/check_radial_section_action.py
```

## Root-Dependent Pairing Evaluation

[root-pairing-evaluation.md](root-pairing-evaluation.md) substitutes the
existing reciprocal arithmetic multiplier into the evaluated section
response. The returned positive pairing is `R_b(s) * |C_-(s)|^2`, and its
defect relative to the unscaled return is `(R_b(s)-1) * |C_-(s)|^2`.
Gamma nonvanishing proves the second factor is strictly positive throughout
the strip. The new Lean lemmas prove this positivity and the exact
critical-line equivalence, not vanishing of the defect at every root.

The same note evaluates the compact density response by four explicit radial
moments. Its mass preservation compares the output with its actual input;
it does not erase a multiplier applied to that input. The section candidate's
second pass similarly reproduces the scaled first output. Neither calculation
is substituted for the unproved comparison with the unscaled output.

The full `check.sh --with-transport` check passed after these additions,
with warnings treated as errors and no new axioms. The five numerical
cases passed at 45-digit precision; the additional fiber-normalized density
test passed separately and is included in the numerical checker's entry point.
The Gamma integral identification remains a written derivation.

The closure connection is also evaluated directly inside the section integral.
`compactClosure_section_evaluation` substitutes `S.closureOutput.1 = K`;
`compactClosure_arithmetic_pairing_defect_zero` then proves the same-input
residual zero for every arithmetic root. Comparing against the unscaled
input instead gives `compactClosure_cross_input_pairing_difference`, retaining
the calculated factor `(R_b(s)-1)`. These are separate checked statements,
not an assumption equating the two residuals.

## Generated Scalar Implementation

[GeneratedReadoutTransport.lean](GeneratedReadoutTransport.lean) constructs
the scalar operator induced by the actual section integral:
`U(s,t)(v) = arithmeticPacketFrame(s,t)[1,1] * v`. Its covariance is proved
by evaluating `P_eps(d*f)(z)`, and one nonzero evaluation uniquely determines
this complex-linear operator. The returned kernel from `ExactClosedState`
gives the same operator when substituted inside the integral. More directly,
`reciprocalReadoutTransport_from_moment_recursion` uses the calculated
`compactMomentReturnedKernel` after every iteration, without any closure
witness or first-pass certificate.

The reference value `1` generates the scalar evaluation carrier, so its core
membership is proved directly. The earlier `kernel_transport_pairing_on_core`
theorem is then applied to this concrete operator. Its section-pairing input
is calculated, not postulated: at `t = log b`, the reference pairing is
`denominatorResidual b s`. For positive `b != 1`, preservation is equivalent
to `s.re = 1/2`. A regression at `s = 1/4` checks determinant one together
with failure of pairing preservation; that test parameter is not asserted
to be an arithmetic zero.

This constructs the action on one evaluated scalar. It does not construct
the older theorem's map from the full formal arithmetic jet into a native
section Hilbert space, or prove that every arithmetic root passes the
calculated pairing condition. Run `check.sh --with-transport` to include
this module and its axiom reports.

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
`ExactKernelReproduction.lean`, `KernelGeneratedAction.lean`, and
`RootScalarClosure.lean` into a fresh
temporary import directory, then checks `ArithmeticKernelReturn.lean` and
the standalone `RadialSectionChecks.lean`.
Warnings are treated as errors and axiom audits are printed for all eight
checked source files. The temporary imports are removed on exit.
It can also be invoked by its absolute path from another working directory.
To check the preserved supplementary transport module as well, use:

```sh
sh papers/riemann-hypothesis/spectral-compatibility-proof/check.sh --with-transport
```

The script prints an axiom audit for the signed reproduction results as well
as the existing spectral and algebraic endpoints.
Before the radial addition, the complete check and optional transport module
passed with warnings treated as errors,
with only `propext`, `Classical.choice`, and `Quot.sound` in the printed
dependencies. The new standalone radial module also passed directly, along
with its numerical companion at 60-digit working precision. The combined
script was syntax-checked but not rerun after adding that standalone check.
There are no added axioms or unfinished proofs in these checked modules.
The canonical coefficient return has no `hreturn` argument. The retained
scaled-packet RH endpoint remains conditional on its explicitly stated `hreturn`.

The original spectral and resolvent formulations remain available. The new
covariance route supplies their spectral-inclusion premise from the earlier
action identities; no project-specific axioms or interfaces were introduced.
