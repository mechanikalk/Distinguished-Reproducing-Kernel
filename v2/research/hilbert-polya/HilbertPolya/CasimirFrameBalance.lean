import HilbertPolya.ConjugateAntipodalTransfer

/-!
Exact balance identities for the native four-marker Gram and the existing
parameter frame. For non-real parameters, Casimir reality, partner-frame
coincidence, conjugate-antipodal symmetry, and equal opposite-channel norms
have precisely the critical-line locus. On the real axis the Casimir remains
real without these frame conditions; this exception is explicit below.

These are finite algebraic identities. Neither a conjugate-linear symmetry nor
a zero of an arithmetic readout is asserted to supply a self-adjoint spectral
realization or the channel-balance condition.
-/

noncomputable section
namespace HilbertPolya.CasimirFrameBalance

open Matrix HilbertPolya.ResponseJet HilbertPolya.CasimirChannelMetric
  HilbertPolya.NativePersistentGram HilbertPolya.AntipodalMetricTransfer
  HilbertPolya.ConjugateAntipodalTransfer

/-- Conjugation followed by functional reflection of the parameter. -/
def partnerParam (s : ℂ) : ℂ := 1 - star s

theorem partnerParam_involutive (s : ℂ) : partnerParam (partnerParam s) = s := by
  simp [partnerParam]

theorem partnerParam_eq_self_iff (s : ℂ) :
    partnerParam s = s ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp [partnerParam] at hr
    linarith
  · intro h
    apply Complex.ext <;> norm_num [partnerParam, h]

/-- The partner identity holds on the entire complex parameter plane. -/
theorem parameterFrame_conjugate_antipodal_partner (s : ℂ) :
    antipodalSwap * conjMatrix (parameterFrame s) * antipodalSwap =
      parameterFrame (partnerParam s) := by
  rw [parameterFrame_conjugation, parameterFrame_reflection, Matrix.mul_assoc,
    ← pow_two, antipodalSwap_square, Matrix.mul_one]
  rfl

/-- The entries retain the full parameter, even at the two singular frames. -/
theorem parameterFrame_eq_iff (s w : ℂ) :
    parameterFrame s = parameterFrame w ↔ s = w := by
  constructor
  · intro h
    have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 2 2) h
    simpa [parameterFrame] using he
  · rintro rfl
    rfl

theorem partnerFrame_eq_self_iff (s : ℂ) :
    parameterFrame (partnerParam s) = parameterFrame s ↔ s.re = 1 / 2 := by
  rw [parameterFrame_eq_iff, partnerParam_eq_self_iff]

/-- Both reflections preserve the Casimir polynomial in their respective sense. -/
theorem casimir_partnerParam (s : ℂ) :
    casimir (partnerParam s) = star (casimir s) := by
  simp only [partnerParam, casimir, StarMul.star_mul, star_sub, star_ofNat, star_one]
  ring

theorem casimir_im (s : ℂ) :
    (casimir s).im = 4 * (2 * s.re - 1) * s.im := by
  simp [casimir, Complex.mul_im, Complex.mul_re]
  ring

theorem casimir_partner_eq_self_iff_im_zero (s : ℂ) :
    casimir (partnerParam s) = casimir s ↔ (casimir s).im = 0 := by
  rw [casimir_partnerParam]
  exact Complex.conj_eq_iff_im

/-- Real parameters are an additional, essential component of Casimir reality. -/
theorem casimir_im_zero_iff (s : ℂ) :
    (casimir s).im = 0 ↔ s.re = 1 / 2 ∨ s.im = 0 := by
  rw [casimir_im, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left
      nlinarith
    · exact Or.inr h
  · rintro (h | h)
    · left
      rw [h]
      norm_num
    · exact Or.inr h

theorem casimir_partner_eq_self_iff (s : ℂ) :
    casimir (partnerParam s) = casimir s ↔ s.re = 1 / 2 ∨ s.im = 0 := by
  rw [casimir_partner_eq_self_iff_im_zero, casimir_im_zero_iff]

theorem casimir_im_zero_iff_critical_line_of_im_ne_zero (s : ℂ) (hi : s.im ≠ 0) :
    (casimir s).im = 0 ↔ s.re = 1 / 2 := by
  rw [casimir_im_zero_iff, or_iff_left hi]

/-- The actual marker Gram, pulled back by the already evaluated parameter frame. -/
def nativePullbackGram (compact : Bool) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (parameterFrame s).conjTranspose * gram compact * parameterFrame s

theorem nativePullbackGram_diag_zero (compact : Bool) (s : ℂ) :
    nativePullbackGram compact s 0 0 =
      (Complex.normSq (1 - s) : ℂ) * gram compact 0 0 := by
  simp [nativePullbackGram, parameterFrame, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal, Fin.sum_univ_four,
    Complex.normSq_eq_conj_mul_self]
  ring

theorem nativePullbackGram_diag_two (compact : Bool) (s : ℂ) :
    nativePullbackGram compact s 2 2 =
      (Complex.normSq s : ℂ) * gram compact 0 0 := by
  have h20 : gram compact 2 2 = gram compact 0 0 := gram_antipodal compact 0 0
  simp [nativePullbackGram, parameterFrame, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal, Fin.sum_univ_four,
    Complex.normSq_eq_conj_mul_self, h20]
  ring

theorem nativePullbackGram_channel_imbalance (compact : Bool) (s : ℂ) :
    nativePullbackGram compact s 2 2 - nativePullbackGram compact s 0 0 =
      ((2 * s.re - 1 : ℝ) : ℂ) * gram compact 0 0 := by
  rw [nativePullbackGram_diag_two, nativePullbackGram_diag_zero, ← sub_mul]
  congr 1
  exact_mod_cast normSq_sub_normSq_one_sub s

/-- No division or non-real hypothesis is needed for the exact defect identity. -/
theorem native_gram_casimir_im_identity (compact : Bool) (s : ℂ) :
    4 * (s.im : ℂ) *
        (nativePullbackGram compact s 2 2 - nativePullbackGram compact s 0 0) =
      ((casimir s).im : ℂ) * gram compact 0 0 := by
  rw [nativePullbackGram_channel_imbalance, casimir_im]
  push_cast
  ring

theorem gram_zero_zero_ne_zero (compact : Bool) : gram compact 0 0 ≠ 0 := by
  rw [gram_formula]
  cases compact <;> norm_num

theorem nativePullbackGram_balanced_iff_critical_line (compact : Bool) (s : ℂ) :
    nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ↔
      s.re = 1 / 2 := by
  rw [← sub_eq_zero, nativePullbackGram_channel_imbalance,
    mul_eq_zero, or_iff_left (gram_zero_zero_ne_zero compact), Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- A real parameter away from the midpoint has real Casimir and unequal norms. -/
theorem real_axis_exception (compact : Bool) (s : ℂ)
    (hi : s.im = 0) (hr : s.re ≠ 1 / 2) :
    casimir (partnerParam s) = casimir s ∧
      parameterFrame (partnerParam s) ≠ parameterFrame s ∧
      nativePullbackGram compact s 2 2 ≠ nativePullbackGram compact s 0 0 := by
  exact ⟨(casimir_partner_eq_self_iff s).mpr (Or.inr hi),
    fun h => hr ((partnerFrame_eq_self_iff s).mp h),
    fun h => hr ((nativePullbackGram_balanced_iff_critical_line compact s).mp h)⟩

/-- The diagonal entries of the linear antipodal metric defect record the
opposite-channel norm imbalance. This does not assert full matrix invariance. -/
theorem nativePullbackGram_antipodal_defect_zero (compact : Bool) (s : ℂ) :
    (antipodalSwap.conjTranspose * nativePullbackGram compact s * antipodalSwap -
      nativePullbackGram compact s) 0 0 =
      ((2 * s.re - 1 : ℝ) : ℂ) * gram compact 0 0 := by
  simp only [Matrix.sub_apply, antipodal_conjugation]
  exact nativePullbackGram_channel_imbalance compact s

theorem nativePullbackGram_antipodal_defect_two (compact : Bool) (s : ℂ) :
    (antipodalSwap.conjTranspose * nativePullbackGram compact s * antipodalSwap -
      nativePullbackGram compact s) 2 2 =
      -((2 * s.re - 1 : ℝ) : ℂ) * gram compact 0 0 := by
  simp only [Matrix.sub_apply, antipodal_conjugation]
  change nativePullbackGram compact s 0 0 - nativePullbackGram compact s 2 2 = _
  have h := nativePullbackGram_channel_imbalance compact s
  linear_combination -h

/-- The requested same-parameter symmetry is equivalent to balance at every s. -/
theorem native_channel_balance_iff_conjugate_symmetry (compact : Bool) (s : ℂ) :
    nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ↔
      antipodalSwap * conjMatrix (parameterFrame s) = parameterFrame s * antipodalSwap := by
  rw [nativePullbackGram_balanced_iff_critical_line, parameterFrame_conjugate_iff]

/-- The complete equivalence chain for non-real parameters, including frame
coincidence and equality of the partner Casimir bands. -/
theorem nonreal_balance_equivalences (compact : Bool) (s : ℂ) (hi : s.im ≠ 0) :
    (casimir (partnerParam s) = casimir s ↔ (casimir s).im = 0) ∧
    ((casimir s).im = 0 ↔
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0) ∧
    (nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ↔
      parameterFrame (partnerParam s) = parameterFrame s) ∧
    (parameterFrame (partnerParam s) = parameterFrame s ↔
      antipodalSwap * conjMatrix (parameterFrame s) = parameterFrame s * antipodalSwap) ∧
    (antipodalSwap * conjMatrix (parameterFrame s) =
      parameterFrame s * antipodalSwap ↔ s.re = 1 / 2) := by
  refine ⟨casimir_partner_eq_self_iff_im_zero s, ?_, ?_, ?_,
    parameterFrame_conjugate_iff s⟩
  · rw [casimir_im_zero_iff_critical_line_of_im_ne_zero s hi,
      nativePullbackGram_balanced_iff_critical_line]
  · rw [nativePullbackGram_balanced_iff_critical_line, partnerFrame_eq_self_iff]
  · rw [partnerFrame_eq_self_iff, parameterFrame_conjugate_iff]

end HilbertPolya.CasimirFrameBalance
