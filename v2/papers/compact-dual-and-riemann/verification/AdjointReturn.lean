import ReflectedRootBounds

/-! Classical comparison for Section 8. The arithmetic and formal-series objects
are those of the existing classical root development. The native incidence
proof has no dependence on this file. -/

namespace CompactDualSpectrum
open CompactDualKernelRoot
open scoped ComplexConjugate Topology
open Filter

/-- Conjugate the values and the parameter together. The proof uses the
difference quotient on the punctured neighbourhood of zero. -/
private theorem conjugate_differentiable {f : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ f (conj z)) :
    DifferentiableAt ℂ (fun w => conj (f (conj w))) z := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using hw
  have hd := (hasDerivAt_iff_tendsto_slope_zero.mp h.hasDerivAt).comp hc
  have result := (Complex.continuous_conj.tendsto _).comp hd
  apply HasDerivAt.differentiableAt (f' := conj (deriv f (conj z)))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def, smul_eq_mul, map_add, map_mul, map_sub, map_inv₀,
    starRingEnd_self_apply] using result

/-- Conjugation on the classical zeta function away from its pole. -/
theorem zeta_conjugate_off_pole {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  let D := ({1} : Set ℂ)ᶜ
  have ho : IsOpen D := isClosed_singleton.isOpen_compl
  have hf : AnalyticOnNhd ℂ riemannZeta D :=
    DifferentiableOn.analyticOnNhd
      (fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt) ho
  have hg : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) D := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    apply DifferentiableAt.differentiableWithinAt
    apply conjugate_differentiable
    apply differentiableAt_riemannZeta
    intro h
    exact hz (by simpa using congrArg (conj : ℂ → ℂ) h)
  have connected : IsPreconnected D :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  have agree : riemannZeta =ᶠ[𝓝 (2 : ℂ)] (fun z => conj (riemannZeta (conj z))) := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
    filter_upwards [hV] with z hz
    change 1 < z.re at hz
    rw [zeta_eq_tsum_one_div_nat_cpow hz,
        zeta_eq_tsum_one_div_nat_cpow (s := conj z) (by simpa using hz), Complex.conj_tsum]
    apply tsum_congr
    intro k
    rw [map_div₀, map_one, ← Complex.conj_cpow _ _ (by simp [Real.pi_ne_zero.symm]), map_natCast]
  have h := hf.eqOn_of_preconnected_of_eventuallyEq hg connected
    (show (2 : ℂ) ∈ D by norm_num [D]) agree (show s ∈ D from hs)
  simpa using congrArg (conj : ℂ → ℂ) h.symm

/-- Apply the original kernel recursion between the forward and backward steps.
Here s labels the forward action and b labels the action whose adjoint is used. -/
noncomputable def reproducedLoop (s b : ℂ) (t : ℝ) (n : ℕ) (F : PowerSeries ℂ) :=
  backwardScale b t
    (noncompactKernelResponseStep^[n] (noncompactCoefficient, forwardScale s t F)).2

theorem reproducedLoop_same (s : ℂ) (t : ℝ) (n : ℕ) (F : PowerSeries ℂ) :
    reproducedLoop s s t n F = twoSidedStep s t F := by
  rw [reproducedLoop, noncompactKernelResponseStep_recursion]
  rfl

/-- The adjoint at the conjugate of the functional-equation partner
undoes the original scale after arbitrarily many exact reproductions. -/
theorem reproducedLoop_reflected (s : ℂ) (t : ℝ) (n : ℕ) (F : PowerSeries ℂ) :
    reproducedLoop s (conj (1 - s)) t n F = F := by
  have h : scaleCharacter (conj (1 - s)) t = conj (scaleCharacter s (-t)) := by
    unfold scaleCharacter
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.ofReal_neg,
      map_neg, Complex.conj_ofReal]
    ring
  rw [reproducedLoop, noncompactKernelResponseStep_recursion, backwardScale, h]
  change conj (conj (scaleCharacter s (-t))) • forwardScale s t F = F
  rw [starRingEnd_self_apply]
  exact forwardScale_inverse_loop s t F

/-- Start with an actual nontrivial classical zero. The two zeta roots
give the same normalized germ, and the reflected adjoint returns it. -/
theorem zeta_zero_reflected_return {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ k : ℕ, s = -2 * (k + 1)) :
    ∃ r q : ArithmeticRoot, r.val = s ∧ q.val = 1 - s ∧ riemannZeta q.val = 0 ∧
      riemannZeta (conj q.val) = 0 ∧
      arithmeticKernelReadout (rootVector q) = arithmeticKernelReadout (rootVector r) ∧
      PowerSeries.coeff 0 (arithmeticKernelReadout (rootVector r)) = 1 ∧
      ∀ (t : ℝ) (n : ℕ), reproducedLoop s (conj q.val) t n
        (arithmeticKernelReadout (rootVector r)) = arithmeticKernelReadout (rootVector r) := by
  let r : ArithmeticRoot := ⟨s, arithmetic_coverage hz hnt⟩
  obtain ⟨q, hq, hzero⟩ := exists_reflected_zeta_root r hz
  refine ⟨r, q, rfl, hq, hzero, ?_, ?_, arithmeticKernelReadout_normalized r, ?_⟩
  · have h1 : q.val ≠ 1 := by
      intro he
      have hlt := q.property.1.2
      rw [he, Complex.one_re] at hlt
      exact (lt_irrefl _ hlt)
    rw [zeta_conjugate_off_pole h1, hzero, map_zero]
  · rw [arithmeticKernelReadout_root, arithmeticKernelReadout_root,
      kernelRootGerm, kernelRootGerm, hq, radialResponse_reciprocal]
  · intro t n
    rw [hq]
    exact reproducedLoop_reflected r.val t n _

/-- Only the constant coefficient is observed after the same-label loop. -/
noncomputable def returnedConstant (s : ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  PowerSeries.coeff 0 (reproducedLoop s s t n (radialResponse s))

theorem returnedConstant_eq (s : ℂ) (t : ℝ) (n : ℕ) :
    returnedConstant s t n = (Real.exp ((2 * s.re - 1) * t) : ℂ) := by
  rw [returnedConstant, reproducedLoop_same, twoSidedStep_eq, map_smul,
    radialResponse_normalized, smul_eq_mul, mul_one, scaleCharacter_normSq]

/-- Equality on the two representatives is already equivalent to full return.
This works even at scale zero, when both statements hold automatically. -/
theorem reflected_constant_iff_return (s : ℂ) (t : ℝ) (n : ℕ) :
    returnedConstant s t n = returnedConstant (1 - s) t n ↔
      twoSidedStep s t (radialResponse s) = radialResponse s := by
  rw [returnedConstant_eq, returnedConstant_eq, Complex.sub_re, Complex.one_re,
    Complex.ofReal_inj, Real.exp_injective.eq_iff,
    twoSidedStep_return_iff_normSq s t (radialResponse_ne_zero s),
    scaleCharacter_normSq, Real.exp_eq_one_iff]
  constructor <;> intro h <;> linarith

/-- The same question restricted to genuine zeros. A well-defined returned
constant on their normalized series is equivalent to the classical statement. -/
theorem constant_on_zeta_germs_iff_RH {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    (∀ r q : ArithmeticRoot, riemannZeta r.val = 0 → riemannZeta q.val = 0 →
      radialResponse r.val = radialResponse q.val →
      returnedConstant r.val t n = returnedConstant q.val t n) ↔ RiemannHypothesis := by
  rw [← two_sided_closure_iff_RH ht]
  constructor
  · intro desc r hr
    obtain ⟨q, hq, hz⟩ := exists_reflected_zeta_root r hr
    have h := desc r q hr hz (by rw [hq, radialResponse_reciprocal])
    rw [hq] at h
    rw [arithmeticKernelReadout_root, kernelRootGerm]
    exact (reflected_constant_iff_return r.val t n).mp h
  · intro closed r q hr hq _
    have fixed (a : ArithmeticRoot) (ha : riemannZeta a.val = 0) :
        returnedConstant a.val t n = 1 := by
      have ret := closed a ha
      rw [arithmeticKernelReadout_root, kernelRootGerm] at ret
      rw [returnedConstant, reproducedLoop_same, ret, radialResponse_normalized]
    exact (fixed r hr).trans (fixed q hq).symm

/-- A test at an arbitrary strip parameter. No assertion that it is a zero. -/
theorem reproduced_series_without_adjoint (n : ℕ) :
    ∃ s : ℂ, s ∈ criticalStrip ∧ radialResponse (1 - s) = radialResponse s ∧
      noncompactKernelResponseStep^[n] (noncompactCoefficient, radialResponse s) =
        (noncompactCoefficient, radialResponse s) ∧
      reproducedLoop s (conj (1 - s)) 1 n (radialResponse s) = radialResponse s ∧
      reproducedLoop s s 1 n (radialResponse s) ≠ radialResponse s := by
  let s : ℂ := 3 / 4 + Complex.I
  have h : s.re = 3 / 4 := by norm_num [s]
  refine ⟨s, ?_, radialResponse_reciprocal s,
    noncompactKernelResponseStep_recursion _ n, reproducedLoop_reflected _ _ _ _, ?_⟩
  · change 0 < s.re ∧ s.re < 1
    rw [h]
    norm_num
  · rw [reproducedLoop_same, ne_eq,
      twoSidedStep_return_iff s one_ne_zero (radialResponse_ne_zero s), h]
    norm_num

end CompactDualSpectrum

#print axioms CompactDualSpectrum.zeta_conjugate_off_pole
#print axioms CompactDualSpectrum.reproducedLoop_same
#print axioms CompactDualSpectrum.reproducedLoop_reflected
#print axioms CompactDualSpectrum.zeta_zero_reflected_return
#print axioms CompactDualSpectrum.returnedConstant_eq
#print axioms CompactDualSpectrum.reflected_constant_iff_return
#print axioms CompactDualSpectrum.constant_on_zeta_germs_iff_RH
#print axioms CompactDualSpectrum.reproduced_series_without_adjoint
