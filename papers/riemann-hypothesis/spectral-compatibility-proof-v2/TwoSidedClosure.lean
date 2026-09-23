import ArithmeticKernelReturn

/-! Two-sided (forward/backward) scale recursion on the root response, coupled
to the kernel transport.

The joint step in RootScalarClosure is the identity on every response at the
canonical kernel (audited at the end of this file), so its fixed point holds
for every complex parameter and cannot select the critical line. Here the
backward step is the ADJOINT of the forward step for the coefficientwise
Hermitian pairing, not its inverse. The forward/inverse loop closes for every
parameter; the forward/adjoint loop closes exactly when the scale character
is unimodular, i.e. on the critical line. The kernel component is transported
by the same packet, and its return is proved to be the same condition as the
response return, so the two components close together or not at all.

What is proved: the closure condition is calculated, not supplied. What is not
proved: that the closure occurs at the zeta roots. `two_sided_closure_iff_RH`
shows that residual input is exactly RH. -/

namespace CompactDualSpectrum

/-- The scale character of parameter `s` at logarithmic scale `t`. -/
noncomputable def scaleCharacter (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((s - 1 / 2) * (t : ℂ))

theorem scaleCharacter_ne_zero (s : ℂ) (t : ℝ) : scaleCharacter s t ≠ 0 :=
  Complex.exp_ne_zero _

theorem scaleCharacter_normSq (s : ℂ) (t : ℝ) :
    Complex.normSq (scaleCharacter s t) = Real.exp ((2 * s.re - 1) * t) := by
  have hre : ((s - 1 / 2) * (t : ℂ)).re = (s.re - 1 / 2) * t := by
    simp [Complex.mul_re]
  rw [Complex.normSq_eq_norm_sq, scaleCharacter, Complex.norm_exp, hre, pow_two,
    ← Real.exp_add]
  congr 1
  ring

/-- Unimodularity of the character is the critical line, for a nonzero scale. -/
theorem scaleCharacter_normSq_eq_one_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) :
    Complex.normSq (scaleCharacter s t) = 1 ↔ s.re = 1 / 2 := by
  rw [scaleCharacter_normSq, Real.exp_eq_one_iff, mul_eq_zero, or_iff_left ht]
  constructor <;> intro h <;> linarith

/-- The character agrees with the existing arithmetic scale action on root vectors. -/
theorem rootScale_eq_scaleCharacter (t : ℝ) (r : ArithmeticRoot) :
    rootScale t (rootVector r) = scaleCharacter r.val t • rootVector r :=
  rootScale_character t r

/-- Forward transport of a formal response. -/
noncomputable def forwardScale (s : ℂ) (t : ℝ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  scaleCharacter s t • F

/-- Backward transport: the adjoint of `forwardScale` for the coefficientwise
Hermitian pairing. It multiplies by the conjugate character, not its inverse. -/
noncomputable def backwardScale (s : ℂ) (t : ℝ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  star (scaleCharacter s t) • F

/-- Coefficientwise adjointness: `⟨forward F, G⟩_m = ⟨F, backward G⟩_m`. -/
theorem forwardScale_backwardScale_adjoint (s : ℂ) (t : ℝ) (F G : PowerSeries ℂ) (m : ℕ) :
    star (PowerSeries.coeff m (forwardScale s t F)) * PowerSeries.coeff m G =
      star (PowerSeries.coeff m F) * PowerSeries.coeff m (backwardScale s t G) := by
  simp only [forwardScale, backwardScale, map_smul, smul_eq_mul, star_mul']
  ring

/-- The forward/INVERSE loop closes for every parameter. It carries no
information about the line; this is the loop the packet pairing computes. -/
theorem forwardScale_inverse_loop (s : ℂ) (t : ℝ) (F : PowerSeries ℂ) :
    forwardScale s (-t) (forwardScale s t F) = F := by
  have h : scaleCharacter s (-t) * scaleCharacter s t = 1 := by
    rw [scaleCharacter, scaleCharacter, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  simp only [forwardScale, smul_smul, h, one_smul]

/-- One two-sided pass: forward, then its adjoint. -/
noncomputable def twoSidedStep (s : ℂ) (t : ℝ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  backwardScale s t (forwardScale s t F)

/-- The loop multiplies by the squared modulus of the character. -/
theorem twoSidedStep_eq (s : ℂ) (t : ℝ) (F : PowerSeries ℂ) :
    twoSidedStep s t F = ((Complex.normSq (scaleCharacter s t) : ℝ) : ℂ) • F := by
  unfold twoSidedStep backwardScale forwardScale
  rw [smul_smul]
  change ((starRingEnd ℂ) (scaleCharacter s t) * scaleCharacter s t) • F = _
  rw [← Complex.normSq_eq_conj_mul_self]

theorem twoSidedStep_iterate (s : ℂ) (t : ℝ) (F : PowerSeries ℂ) (n : ℕ) :
    (twoSidedStep s t)^[n] F =
      ((Complex.normSq (scaleCharacter s t) ^ n : ℝ) : ℂ) • F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, twoSidedStep_eq, smul_smul]
    congr 1
    push_cast
    ring

/-- One-step return of a nonzero response is unimodularity of the character. -/
theorem twoSidedStep_return_iff_normSq (s : ℂ) (t : ℝ) {F : PowerSeries ℂ} (hF : F ≠ 0) :
    twoSidedStep s t F = F ↔ Complex.normSq (scaleCharacter s t) = 1 := by
  rw [twoSidedStep_eq]
  constructor
  · intro h
    have hc : ((Complex.normSq (scaleCharacter s t) : ℝ) : ℂ) = 1 :=
      scalar_coefficient_one_of_exact_return hF h rfl
    exact_mod_cast hc
  · intro h
    rw [h]
    simp

/-- The closure condition is calculated: return iff critical line. -/
theorem twoSidedStep_return_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) {F : PowerSeries ℂ}
    (hF : F ≠ 0) :
    twoSidedStep s t F = F ↔ s.re = 1 / 2 := by
  rw [twoSidedStep_return_iff_normSq s t hF, scaleCharacter_normSq_eq_one_iff s ht]

/-- A nonempty finite loop closes exactly when one pass does. Positivity of the
multiplier excludes every other root of unity. -/
theorem twoSidedStep_loop_iff (s : ℂ) {t : ℝ} (ht : t ≠ 0) {F : PowerSeries ℂ}
    (hF : F ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (twoSidedStep s t)^[n] F = F ↔ s.re = 1 / 2 := by
  rw [← twoSidedStep_return_iff s ht hF, twoSidedStep_return_iff_normSq s t hF]
  constructor
  · intro hloop
    rw [twoSidedStep_iterate] at hloop
    have hc : ((Complex.normSq (scaleCharacter s t) ^ n : ℝ) : ℂ) = 1 :=
      scalar_coefficient_one_of_exact_return hF hloop rfl
    have hpow : Complex.normSq (scaleCharacter s t) ^ n = 1 := by exact_mod_cast hc
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hn).mp hpow
  · intro h
    have hfix : twoSidedStep s t F = F := (twoSidedStep_return_iff_normSq s t hF).mpr h
    exact Function.iterate_fixed hfix n

/-- The legacy quadratic diagnostic is the inverse of this loop at `t = log b`. -/
theorem twoSidedStep_eq_residual_inv {b : ℝ} (hb : 0 < b) (s : ℂ) (F : PowerSeries ℂ) :
    twoSidedStep s (Real.log b) F = (((denominatorResidual b s)⁻¹ : ℝ) : ℂ) • F := by
  rw [twoSidedStep_eq, scaleCharacter_normSq, denominatorResidual_formula hb,
    Real.rpow_def_of_pos hb, ← Real.exp_neg]
  congr 3
  ring

/-! ## Coupling to the kernel transport

The same packet transports the kernel by coordinate pullback. Its return is
already calculated (`arithmeticCoordinatePullback_preserves_iff`). The joint
step below is a genuine product of the two transports, and the theorem after
it shows both components return under the same condition. -/

/-- Joint transport of `(kernel, response)` by one packet. -/
noncomputable def jointScaleStep (s : ℂ) (t : ℝ) :
    (CompactChart → CompactChart → ℂ) × PowerSeries ℂ →
      (CompactChart → CompactChart → ℂ) × PowerSeries ℂ :=
  Prod.map (arithmeticCoordinatePullback 1 s t) (twoSidedStep s t)

/-- Kernel return and response return are one condition, not two. -/
theorem kernel_return_iff_response_return (r : ArithmeticRoot) {t : ℝ} (ht : t ≠ 0) :
    arithmeticCoordinatePullback 1 r.val t (signedKernel 1) = signedKernel 1 ↔
      twoSidedStep r.val t (arithmeticKernelReadout (rootVector r)) =
        arithmeticKernelReadout (rootVector r) := by
  rw [arithmeticCoordinatePullback_preserves_iff r.val ht,
    twoSidedStep_return_iff r.val ht (arithmeticKernelReadout_ne_zero r)]

/-- Every nonempty joint loop closes exactly on the critical line. -/
theorem jointScaleStep_loop_iff (r : ArithmeticRoot) {t : ℝ} (ht : t ≠ 0)
    {n : ℕ} (hn : n ≠ 0) :
    (jointScaleStep r.val t)^[n] (signedKernel 1, arithmeticKernelReadout (rootVector r)) =
      (signedKernel 1, arithmeticKernelReadout (rootVector r)) ↔ r.val.re = 1 / 2 := by
  rw [jointScaleStep, Prod.map_iterate, Prod.map_apply, Prod.mk.injEq,
    arithmeticCoordinatePullback_recursive_return_iff r.val ht hn,
    twoSidedStep_loop_iff r.val ht (arithmeticKernelReadout_ne_zero r) hn, and_self]

/-! ## Endpoint

The residual input is closure of the two-sided loop at the zeta roots. The
equivalence shows this input is RH itself; nothing here derives it. -/

theorem riemannHypothesis_of_two_sided_closure {t : ℝ} (ht : t ≠ 0)
    (hclosed : ∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      twoSidedStep r.val t (arithmeticKernelReadout (rootVector r)) =
        arithmeticKernelReadout (rootVector r)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_denominator_residual (b := 2) (by norm_num) (by norm_num)
  intro r hr
  apply (denominatorResidual_one_iff (b := 2) (by norm_num) (by norm_num) r.val).mpr
  exact (twoSidedStep_return_iff r.val ht (arithmeticKernelReadout_ne_zero r)).mp
    (hclosed r hr)

theorem two_sided_closure_iff_RH {t : ℝ} (ht : t ≠ 0) :
    (∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      twoSidedStep r.val t (arithmeticKernelReadout (rootVector r)) =
        arithmeticKernelReadout (rootVector r)) ↔ RiemannHypothesis := by
  rw [← denominator_residual_at_zeta_roots_iff_RH (b := 2) (by norm_num) (by norm_num)]
  refine forall₂_congr (fun r _ => ?_)
  rw [twoSidedStep_return_iff r.val ht (arithmeticKernelReadout_ne_zero r),
    denominatorResidual_one_iff (b := 2) (by norm_num) (by norm_num)]

/-! ## Degeneracy audit of the earlier joint recursion

These record why RootScalarClosure's step cannot be a closure criterion. -/

/-- At the canonical kernel the earlier step is the identity on every response. -/
theorem noncompactKernelResponseStep_canonical_id (F : PowerSeries ℂ) :
    noncompactKernelResponseStep (noncompactCoefficient, F) = (noncompactCoefficient, F) :=
  noncompactKernelResponseStep_first_return F

/-- Hence it returns every radial parameter, on or off the line. -/
theorem noncompactKernelResponseStep_blind_to_parameter (s : ℂ) (n : ℕ) :
    noncompactKernelResponseStep^[n]
      (noncompactCoefficient, CompactDualKernelRoot.radialResponse s) =
      (noncompactCoefficient, CompactDualKernelRoot.radialResponse s) :=
  noncompactKernelResponseStep_recursion _ n

/-- The packet pairing computes the forward/inverse loop, which is one for all s. -/
theorem arithmeticPacketFrame_pairing_is_inverse_loop (s : ℂ) (t : ℝ) :
    (arithmeticPacketFrame s t) 0 0 * star ((arithmeticPacketFrame s t) 1 1) = 1 :=
  arithmeticPacketFrame_reciprocal_pairing s t

/-- The `hreturn` premise of the reciprocal-response endpoint is RH itself. -/
theorem reciprocal_hreturn_iff_RH {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    (∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      reciprocalRootResponse r (Real.log b) = arithmeticKernelReadout (rootVector r)) ↔
      RiemannHypothesis := by
  rw [← denominator_residual_at_zeta_roots_iff_RH hb hb1]
  exact forall₂_congr (fun r _ => reciprocalRootResponse_return_iff hb r)

/-- The `hstationary` premise of the compact-kernel-response endpoint is RH itself. -/
theorem stationary_premise_iff_RH :
    (∀ r : ArithmeticRoot, riemannZeta r.val = 0 →
      deriv (compactReciprocalKernelValue r.val) 0 = 0) ↔ RiemannHypothesis := by
  rw [← denominator_residual_at_zeta_roots_iff_RH (b := 2) (by norm_num) (by norm_num)]
  refine forall₂_congr (fun r _ => ?_)
  rw [compactReciprocalKernelValue_stationary_iff,
    denominatorResidual_one_iff (b := 2) (by norm_num) (by norm_num)]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.forwardScale_backwardScale_adjoint
#print axioms CompactDualSpectrum.forwardScale_inverse_loop
#print axioms CompactDualSpectrum.twoSidedStep_return_iff
#print axioms CompactDualSpectrum.twoSidedStep_loop_iff
#print axioms CompactDualSpectrum.twoSidedStep_eq_residual_inv
#print axioms CompactDualSpectrum.kernel_return_iff_response_return
#print axioms CompactDualSpectrum.jointScaleStep_loop_iff
#print axioms CompactDualSpectrum.riemannHypothesis_of_two_sided_closure
#print axioms CompactDualSpectrum.two_sided_closure_iff_RH
#print axioms CompactDualSpectrum.noncompactKernelResponseStep_blind_to_parameter
#print axioms CompactDualSpectrum.reciprocal_hreturn_iff_RH
#print axioms CompactDualSpectrum.stationary_premise_iff_RH
