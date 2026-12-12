import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped Topology Asymptotics ComplexOrder

namespace CompactDualSpectrum.FloorIteration

private def logMoment (A : ℝ) (F : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (Ici A).indicator (fun u : ℝ ↦ ((Real.log u ^ n * F u : ℝ) : ℂ)) t

private theorem moment_locally_integrable {A : ℝ} (hA : 1 ≤ A) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici A)) (n : ℕ) : LocallyIntegrableOn (logMoment A F n) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K _ hK
  unfold logMoment
  rw [integrableOn_indicator_iff measurableSet_Ici]
  apply ContinuousOn.integrableOn_compact (hK.inter_left isClosed_Ici)
  apply Complex.continuous_ofReal.comp_continuousOn
  have hh : ContinuousOn Real.log (Ici A) := by
    intro x hx
    exact (Real.continuousAt_log (by have := mem_Ici.mp hx; linarith)).continuousWithinAt
  exact ((hh.pow n).mul hc).mono inter_subset_left

private theorem moment_growth {A : ℝ} {F : ℝ → ℝ}
    (hF : F =O[atTop] fun t : ℝ ↦ t) (n : ℕ) :
    logMoment A F n =O[atTop] (fun t : ℝ ↦ t ^ (-( -(3/2) : ℝ))) := by
  have hh : (fun t : ℝ ↦ Real.log t ^ n) =O[atTop] (fun t : ℝ ↦ t ^ (1/2:ℝ)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (n : ℝ) (by norm_num : (0:ℝ) < 1/2)).isBigO
  obtain ⟨C,h⟩ := (hh.mul hF).bound
  apply (isBigO_iff).mpr
  refine ⟨C,?_⟩
  filter_upwards [h,eventually_ge_atTop A,eventually_gt_atTop (0:ℝ)] with t ht hAt ht0
  have he : t^((1:ℝ)/2)*t = t^(-(-(3/2):ℝ)) := by
    rw [show -(-(3/2):ℝ) = 1/2 + 1 by norm_num,Real.rpow_add ht0,Real.rpow_one]
  simpa only [logMoment, indicator_of_mem (mem_Ici.mpr hAt), Complex.norm_real,he] using ht

private theorem moment_near_zero {A : ℝ} (hA : 1 ≤ A) (F : ℝ → ℝ) (n : ℕ) :
    logMoment A F n =O[𝓝[>] (0:ℝ)] fun t : ℝ ↦ t ^ (-(-3:ℝ)) := by
  apply (isBigO_iff).mpr
  refine ⟨0,?_⟩
  filter_upwards [(gt_mem_nhds (show (0:ℝ) < A by linarith)).filter_mono nhdsWithin_le_nhds] with t ht
  simp [logMoment,not_le.mpr ht]

private theorem mellin_moment_rep {A : ℝ} (hA : 1 ≤ A) (F : ℝ → ℝ) (n : ℕ) (s : ℂ) :
    mellin (logMoment A F n) s =
      ∫ t in Ici A, (t : ℂ)^(s-1) * ((Real.log t^n * F t : ℝ) : ℂ) := by
  have he : (fun t : ℝ ↦ (t : ℂ)^(s-1) • logMoment A F n t) =
      (Ici A).indicator (fun t ↦ (t : ℂ)^(s-1)*((Real.log t ^ n * F t : ℝ):ℂ)) := by
    funext t
    by_cases ht : t ∈ Ici A <;> simp [logMoment,ht,smul_eq_mul]
  rw [mellin,he,setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr _]
  exact fun t ht ↦ lt_of_lt_of_le (by linarith : 0 < A) ht

private theorem deriv_logMoment {A : ℝ} (hA : 1 ≤ A) {F : ℝ → ℝ} (hc : ContinuousOn F (Ici A))
    (hF : F =O[atTop] fun t : ℝ ↦ t) (n : ℕ) {s : ℂ} (h₁ : -3 < s.re) (h₂ : s.re < -3/2) :
    HasDerivAt (mellin (logMoment A F n)) (mellin (logMoment A F (n+1)) s) s := by
  have H := (mellin_hasDerivAt_of_isBigO_rpow (moment_locally_integrable hA hc n)
    (moment_growth hF n) (by linarith : s.re < -(3/2)) (moment_near_zero hA F n) h₁).2
  convert H using 2
  funext t
  by_cases ht : t ∈ Ici A
  · simp [logMoment,ht,pow_succ]
    change _ = (Real.log t : ℂ) * _
    ring
  · simp [logMoment,ht]

private theorem moments_on_strip {A : ℝ} (hA : 1 ≤ A) {F : ℝ → ℝ} (hc : ContinuousOn F (Ici A))
    (hF : F =O[atTop] fun t : ℝ ↦ t) (n : ℕ) {s : ℂ} (h₁ : -3 < s.re) (h₂ : s.re < -3/2) :
    iteratedDeriv n (mellin (logMoment A F 0)) s = mellin (logMoment A F n) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (mellin (logMoment A F 0)) =ᶠ[𝓝 s] mellin (logMoment A F n) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h₁,
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds h₂] with z hz₁ hz₂
      exact ih hz₁ hz₂
    rw [he.deriv_eq]
    exact (deriv_logMoment hA hc hF n h₁ h₂).deriv

/-- At `s = -2` the derivatives of the tail Mellin transform are the real logarithmic
moments against `t ^ (-3) dt`. Linear growth leaves an open strip of convergence. -/
theorem landau_tail_mellin_moments {A : ℝ} (hA : 1 ≤ A) {F : ℝ → ℝ} (hc : ContinuousOn F (Ici A))
    (hF : F =O[atTop] fun t : ℝ ↦ t) (n : ℕ) :
    iteratedDeriv n (fun s : ℂ ↦ ∫ t in Ici A, (t:ℂ)^(s-1) * (F t:ℂ)) (-2) =
      ((∫ t in Ici A, t^(-3:ℝ) * (Real.log t^n * F t) : ℝ) : ℂ) := by
  have H : (fun s : ℂ ↦ ∫ t in Ici A, (t:ℂ)^(s-1) * (F t:ℂ)) = mellin (logMoment A F 0) := by
    funext s
    simp only [mellin_moment_rep hA, pow_zero, one_mul]
  rw [H,moments_on_strip hA hc hF n (by norm_num) (by norm_num), mellin_moment_rep hA,
    ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  have ht0 : 0 ≤ t := le_trans (by linarith : 0 ≤ A) ht
  dsimp only
  conv_rhs => rw [Complex.ofReal_mul,Complex.ofReal_cpow ht0]
  norm_num

/-- A nonnegative physical tail starting at or above one gives a nonnegative complex
Taylor jet at minus two. -/
theorem landau_tail_mellin_moments_nonneg {A : ℝ} (hA : 1 ≤ A) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici A)) (hF : F =O[atTop] fun t : ℝ ↦ t)
    (hpos : ∀ t ∈ Ici A, 0 ≤ F t) (n : ℕ) :
    0 ≤ iteratedDeriv n (fun s : ℂ ↦ ∫ t in Ici A, (t:ℂ)^(s-1) * (F t:ℂ)) (-2) := by
  rw [landau_tail_mellin_moments hA hc hF n,Complex.zero_le_real]
  apply setIntegral_nonneg measurableSet_Ici
  intro t ht
  have h1 : 1 ≤ t := hA.trans ht
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg (pow_nonneg (Real.log_nonneg h1) n) (hpos t ht))


/-- The contribution of a fixed positive finite interval extends to an entire function
of the Mellin exponent. -/
theorem landau_mellin_cutoff_differentiable {A : ℝ} (_hA : 1 ≤ A) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici 1)) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ t in Ico 1 A, (t:ℂ)^(z-1) * (F t:ℂ)) := by
  let K := (Ico 1 A).indicator (fun t ↦ (F t : ℂ))
  have he : (fun z : ℂ ↦ ∫ t in Ico 1 A, (t:ℂ)^(z-1) * (F t:ℂ)) = mellin K := by
    funext z
    have hi : (fun t : ℝ ↦ (t:ℂ)^(z-1) • K t) =
        (Ico 1 A).indicator (fun t ↦ (t:ℂ)^(z-1) * (F t:ℂ)) := by
      funext t
      by_cases ht : t ∈ Ico 1 A <;> simp [K,ht,smul_eq_mul]
    rw [mellin,hi,setIntegral_indicator measurableSet_Ico,inter_eq_right.mpr _]
    exact fun _ h ↦ zero_lt_one.trans_le h.1
  have hci : ContinuousOn (fun t ↦ (F t : ℂ)) (Icc 1 A) :=
    Complex.continuous_ofReal.comp_continuousOn (hc.mono Icc_subset_Ici_self)
  have hint : Integrable K := (integrable_indicator_iff measurableSet_Ico).mpr
    (hci.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  rw [he]
  intro z
  apply mellin_differentiableAt_of_isBigO_rpow (hint.locallyIntegrable.locallyIntegrableOn _)
    (a := z.re+1) (b := z.re-1)
  · apply IsBigO.of_bound 0
    filter_upwards [eventually_gt_atTop A] with t ht
    simp [K,ht.not_gt]
  · linarith
  · apply IsBigO.of_bound 0
    filter_upwards [(gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht
    simp [K,ht.not_ge]
  · linarith

/-- Absolute convergence of the linearly growing tail throughout `Re z < -1`. -/
theorem landau_mellin_tail_integrable {A : ℝ} (hA : 1 ≤ A) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici A)) (hF : F =O[atTop] fun t : ℝ ↦ t)
    {z : ℂ} (hz : z.re < -1) :
    IntegrableOn (fun t : ℝ ↦ (t:ℂ)^(z-1) * (F t:ℂ)) (Ici A) := by
  have htop : logMoment A F 0 =O[atTop] fun t : ℝ ↦ t ^ (-(-1):ℝ) := by
    obtain ⟨C,hC⟩ := hF.bound
    apply IsBigO.of_bound C
    filter_upwards [hC,eventually_ge_atTop A] with t ht hAt
    simpa [logMoment, hAt] using ht
  have hbot : logMoment A F 0 =O[𝓝[>] (0:ℝ)] fun t : ℝ ↦ t ^ (-(z.re-1)) := by
    apply IsBigO.of_bound 0
    filter_upwards [(gt_mem_nhds (show (0:ℝ) < A by linarith)).filter_mono nhdsWithin_le_nhds] with t ht
    simp [logMoment,ht.not_ge]
  have h := mellinConvergent_of_isBigO_rpow (moment_locally_integrable hA hc 0) htop hz hbot (by linarith)
  have hi : (fun t : ℝ ↦ (t:ℂ)^(z-1) • logMoment A F 0 t) =
      (Ici A).indicator (fun t ↦ (t:ℂ)^(z-1) * (F t:ℂ)) := by
    funext t
    by_cases ht : t ∈ Ici A <;> simp [logMoment,ht,smul_eq_mul]
  rw [MellinConvergent, hi, integrableOn_indicator_iff measurableSet_Ici] at h
  exact h.mono_set (fun t ht ↦ ⟨ht, lt_of_lt_of_le (by linarith : 0 < A) ht⟩)

/-- On its convergence half-plane the entire finite-interval contribution and the
tail have sum equal to the Mellin transform from one onwards. -/
theorem landau_mellin_tail_split {A : ℝ} (hA : 1 ≤ A) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Ici 1)) (hF : F =O[atTop] fun t : ℝ ↦ t)
    {z : ℂ} (hz : z.re < -1) :
    (∫ t in Ici (1:ℝ), (t:ℂ)^(z-1) * (F t:ℂ)) =
      (∫ t in Ico 1 A, (t:ℂ)^(z-1) * (F t:ℂ)) + ∫ t in Ici A, (t:ℂ)^(z-1) * (F t:ℂ) := by
  have hint := landau_mellin_tail_integrable (A := 1) le_rfl hc hF hz
  have hu : Ico 1 A ∪ Ici A = Ici 1 := by
    ext t
    simp only [mem_union,mem_Ico,mem_Ici]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hA.trans h
    · intro ht
      by_cases h : t < A
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (not_lt.mp h)
  rw [← hu]
  apply setIntegral_union (disjoint_left.mpr fun _ h h' ↦ h.2.not_ge h') measurableSet_Ici
    (hint.mono_set Ico_subset_Ici_self) (hint.mono_set (Ici_subset_Ici.mpr hA))

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.landau_tail_mellin_moments
#print axioms CompactDualSpectrum.FloorIteration.landau_tail_mellin_moments_nonneg

#print axioms CompactDualSpectrum.FloorIteration.landau_mellin_cutoff_differentiable
#print axioms CompactDualSpectrum.FloorIteration.landau_mellin_tail_integrable
#print axioms CompactDualSpectrum.FloorIteration.landau_mellin_tail_split
