import HilbertPolya.DeformedProjectorHardy

/-!
Finite endpoint energy under positive stiffness alone. The stiffness need only
be positive on the edges used by the finite truncation. No initial lower bound
or increment condition is required for strict energy positivity and negative
real Casimir values. Casimir-pullback roots consequently lie in the open
critical strip; the nonreal roots lie on its middle line and admit the existing
positive two-component energy metric. Real roots inside the strip are not
excluded by this weaker class. No arithmetic zero identification is asserted.
-/

noncomputable section
namespace HilbertPolya.PositiveStiffnessEnergy

open Finset
open HilbertPolya.ResponseJet
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.DeformedProjectorHardy

/-- Only the finitely many edge coefficients entering the energy need be nonnegative. -/
theorem deformedDifferenceEnergy_nonneg_of_nonneg_on (s : ℕ → ℝ)
    (N : ℕ) (hs : ∀ d ≤ N, 0 ≤ s d) (v : ℕ → ℂ) :
    0 ≤ deformedDifferenceEnergy s N v := by
  unfold deformedDifferenceEnergy
  apply sum_nonneg
  intro d hd
  exact mul_nonneg (mul_nonneg (by positivity) (hs d (by simpa using mem_range.mp hd)))
    (Complex.normSq_nonneg _)

theorem deformedDifferenceEnergy_nonneg_of_pos (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (N : ℕ) (v : ℕ → ℂ) :
    0 ≤ deformedDifferenceEnergy s N v :=
  deformedDifferenceEnergy_nonneg_of_nonneg_on s N (fun d _ => le_of_lt (hs d)) v

private theorem eq_next_of_deformedDifferenceEnergy_zero (s : ℕ → ℝ)
    (N : ℕ) (hs : ∀ d ≤ N, 0 < s d) (v : ℕ → ℂ)
    (he : deformedDifferenceEnergy s N v = 0) (d : ℕ) (hd : d ≤ N) :
    v d = v (d + 1) := by
  have hle : ((d : ℝ) + 1) * ((d : ℝ) + 2) * s d *
      Complex.normSq (v (d + 1) - v d) ≤ deformedDifferenceEnergy s N v := by
    unfold deformedDifferenceEnergy
    apply single_le_sum
      (f := fun i : ℕ => ((i : ℝ) + 1) * ((i : ℝ) + 2) * s i *
        Complex.normSq (v (i + 1) - v i)) (a := d)
    · intro i hi
      exact mul_nonneg (mul_nonneg (by positivity) (le_of_lt (hs i (by
        have := mem_range.mp hi
        omega)))) (Complex.normSq_nonneg _)
    · exact mem_range.mpr (by omega)
  rw [he] at hle
  have hcoef : 0 < ((d : ℝ) + 1) * ((d : ℝ) + 2) * s d :=
    mul_pos (by positivity) (hs d hd)
  have hnorm : Complex.normSq (v (d + 1) - v d) = 0 := by
    have hn := Complex.normSq_nonneg (v (d + 1) - v d)
    nlinarith
  exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hnorm)).symm

/-- A zero exterior value removes the constant-vector kernel of the finite
positive edge energy. -/
theorem deformedDifferenceEnergy_pos_of_pos_on (s : ℕ → ℝ) (N : ℕ)
    (hs : ∀ d ≤ N, 0 < s d) (v : ℕ → ℂ)
    (hb : v (N + 1) = 0) (hv : ∃ d ≤ N, v d ≠ 0) :
    0 < deformedDifferenceEnergy s N v := by
  have hnonneg := deformedDifferenceEnergy_nonneg_of_nonneg_on s N
    (fun d hd => le_of_lt (hs d hd)) v
  by_contra h
  have he : deformedDifferenceEnergy s N v = 0 := by linarith
  have hconst : ∀ d ≤ N + 1, v d = v 0 := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      exact (eq_next_of_deformedDifferenceEnergy_zero s N hs v he d (by omega)).symm.trans
        (ih (by omega))
  have h0 : v 0 = 0 := (hconst (N + 1) le_rfl).symm.trans hb
  obtain ⟨d, hd, hvd⟩ := hv
  exact hvd ((hconst d (by omega)).trans h0)

theorem deformedDifferenceEnergy_pos_of_pos (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (N : ℕ) (v : ℕ → ℂ) (hb : v (N + 1) = 0) (hv : ∃ d ≤ N, v d ≠ 0) :
    0 < deformedDifferenceEnergy s N v :=
  deformedDifferenceEnergy_pos_of_pos_on s N (fun d _ => hs d) v hb hv

/-- A finite weak match with positive edges has real, strictly negative Casimir. -/
theorem real_negative_of_deformed_weak_match_of_pos_on (s : ℕ → ℝ)
    (N : ℕ) (hs : ∀ d ≤ N, 0 < s d) (μ : ℂ) (v : ℕ → ℂ)
    (hb : v (N + 1) = 0) (hv : ∃ d ≤ N, v d ≠ 0)
    (hm : deformedWeakResidual s N μ v = 0) :
    μ.im = 0 ∧ μ.re < 0 := by
  have hp := rankNorm_pos N v hv
  have he := deformedDifferenceEnergy_pos_of_pos_on s N hs v hb hv
  have hres : deformedWeakResidual s N μ v =
      -(deformedDifferenceEnergy s N v : ℂ) - μ * (rankNorm N v : ℂ) := by
    rw [deformedWeakResidual, deformedQuadratic_eq_neg_energy s N v hb]
  have hi := congrArg Complex.im (hm.symm.trans hres)
  have hr := congrArg Complex.re (hm.symm.trans hres)
  simp only [Complex.zero_im, Complex.zero_re, Complex.sub_im, Complex.neg_im,
    Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.sub_re,
    Complex.neg_re, Complex.mul_re, mul_zero, neg_zero, zero_sub] at hi hr
  constructor <;> nlinarith

theorem real_negative_of_deformed_weak_match_of_pos (s : ℕ → ℝ)
    (hs : ∀ d, 0 < s d) (N : ℕ) (μ : ℂ) (v : ℕ → ℂ)
    (hb : v (N + 1) = 0) (hv : ∃ d ≤ N, v d ≠ 0)
    (hm : deformedWeakResidual s N μ v = 0) :
    μ.im = 0 ∧ μ.re < 0 :=
  real_negative_of_deformed_weak_match_of_pos_on s N (fun d _ => hs d) μ v hb hv hm

/-- Local positivity suffices to justify the canonical recurrence at every
row used by a finite truncation. -/
theorem deformedResponse_recurrence_of_pos_on (s : ℕ → ℝ) (N : ℕ)
    (hs : ∀ d ≤ N, 0 < s d) (μ : ℂ) (d : ℕ) (hd : d ≤ N) :
    deformedCoefficient s (deformedResponse s μ) d = μ * deformedResponse s μ d := by
  cases d with
  | zero =>
    unfold deformedCoefficient
    rw [deformedResponse_zero, deformedResponse_one]
    have hs0 : (s 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hs 0 (by omega)))
    have h2s0 : 2 * (s 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs0
    field_simp [h2s0]
    ring
  | succ d =>
    unfold deformedCoefficient
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hrec := deformedResponse_succ_succ s μ d
    have h3 : (d : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : d + 3 ≠ 0)
    have hsd : (s (d + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (hs (d + 1) hd))
    have hden : ((d : ℂ) + 3) * (s (d + 1) : ℂ) ≠ 0 := mul_ne_zero h3 hsd
    have hmul := mul_div_cancel₀
      ((((d : ℂ) + 1) * (s d : ℂ) + ((d : ℂ) + 3) * (s (d + 1) : ℂ) + μ) *
          deformedResponse s μ (d + 1) -
        ((d : ℂ) + 1) * (s d : ℂ) * deformedResponse s μ d) hden
    rw [← hrec] at hmul
    linear_combination hmul

theorem deformedResponse_weakResidual_zero_of_pos_on (s : ℕ → ℝ) (N : ℕ)
    (hs : ∀ d ≤ N, 0 < s d) (μ : ℂ) :
    deformedWeakResidual s N μ (deformedResponse s μ) = 0 := by
  unfold deformedWeakResidual deformedQuadratic rankNorm
  push_cast
  rw [mul_sum]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro d hd
  rw [deformedResponse_recurrence_of_pos_on s N hs μ d (by
    have := mem_range.mp hd
    omega), Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

theorem real_negative_of_deformedResponse_zero_of_pos_on (s : ℕ → ℝ)
    (N : ℕ) (hs : ∀ d ≤ N, 0 < s d) (μ : ℂ)
    (hzero : deformedResponse s μ (N + 1) = 0) :
    μ.im = 0 ∧ μ.re < 0 :=
  real_negative_of_deformed_weak_match_of_pos_on s N hs μ
    (deformedResponse s μ) hzero ⟨0, Nat.zero_le N, by simp⟩
    (deformedResponse_weakResidual_zero_of_pos_on s N hs μ)

theorem real_negative_of_deformedResponse_zero_of_pos (s : ℕ → ℝ)
    (hs : ∀ d, 0 < s d) (N : ℕ) (μ : ℂ)
    (hzero : deformedResponse s μ (N + 1) = 0) :
    μ.im = 0 ∧ μ.re < 0 :=
  real_negative_of_deformedResponse_zero_of_pos_on s N (fun d _ => hs d) μ hzero

/-- A negative real Casimir pulls back to the union of the middle vertical line
and the real segment inside the critical strip. -/
theorem critical_strip_of_casimir_real_negative (z : ℂ)
    (hi : (casimir z).im = 0) (hr : (casimir z).re < 0) :
    0 < z.re ∧ z.re < 1 := by
  rcases (casimir_im_zero_iff z).mp hi with hz | hz
  · rw [hz]
    norm_num
  · simp [casimir, Complex.mul_re, Complex.mul_im, hz] at hr
    constructor
    · by_contra h
      have hle : z.re ≤ 0 := le_of_not_gt h
      have hp : 0 ≤ z.re * (z.re - 1) := mul_nonneg_of_nonpos_of_nonpos hle (by linarith)
      nlinarith
    · by_contra h
      have hle : 1 ≤ z.re := le_of_not_gt h
      have hp : 0 ≤ z.re * (z.re - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith

theorem critical_strip_of_deformedResponse_zero_of_pos_on (s : ℕ → ℝ)
    (N : ℕ) (hs : ∀ d ≤ N, 0 < s d) (z : ℂ)
    (hzero : deformedResponse s (casimir z) (N + 1) = 0) :
    0 < z.re ∧ z.re < 1 := by
  obtain ⟨hi, hr⟩ := real_negative_of_deformedResponse_zero_of_pos_on s N hs (casimir z) hzero
  exact critical_strip_of_casimir_real_negative z hi hr

theorem critical_strip_of_deformedResponse_zero_of_pos (s : ℕ → ℝ)
    (hs : ∀ d, 0 < s d) (N : ℕ) (z : ℂ)
    (hzero : deformedResponse s (casimir z) (N + 1) = 0) :
    0 < z.re ∧ z.re < 1 :=
  critical_strip_of_deformedResponse_zero_of_pos_on s N (fun d _ => hs d) z hzero

/-- The nonreal qualification is essential under positivity without growth. -/
theorem critical_line_of_nonreal_deformedResponse_zero_of_pos_on (compact : Bool)
    (s : ℕ → ℝ) (N : ℕ) (hs : ∀ d ≤ N, 0 < s d) (z : ℂ) (hzim : z.im ≠ 0)
    (hzero : deformedResponse s (casimir z) (N + 1) = 0) :
    z.re = 1 / 2 ∧ AdmitsPositiveEnergy (casimir z) ∧
      nativePullbackGram compact z 2 2 = nativePullbackGram compact z 0 0 := by
  obtain ⟨hi, _⟩ := real_negative_of_deformedResponse_zero_of_pos_on s N hs (casimir z) hzero
  have hzre : z.re = 1 / 2 :=
    (casimir_im_zero_iff_critical_line_of_im_ne_zero z hzim).mp hi
  exact ⟨hzre, (positive_energy_iff_critical_line z).mpr ⟨hzre, hzim⟩,
    (nativePullbackGram_balanced_iff_critical_line compact z).mpr hzre⟩

theorem critical_line_of_nonreal_deformedResponse_zero (compact : Bool)
    (s : ℕ → ℝ) (hs : ∀ d, 0 < s d) (N : ℕ) (z : ℂ) (hzim : z.im ≠ 0)
    (hzero : deformedResponse s (casimir z) (N + 1) = 0) :
    z.re = 1 / 2 ∧ AdmitsPositiveEnergy (casimir z) ∧
      nativePullbackGram compact z 2 2 = nativePullbackGram compact z 0 0 :=
  critical_line_of_nonreal_deformedResponse_zero_of_pos_on compact s N (fun d _ => hs d)
    z hzim hzero

end HilbertPolya.PositiveStiffnessEnergy
