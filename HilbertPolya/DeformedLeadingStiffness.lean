import HilbertPolya.DeformedBinomialBridge

/-!
Scalar reconstruction of stiffness from normalized positive leading data.
The reciprocal factorial/product sequence is defined algebraically here; its
identification with coefficients of the actual response and Newton polynomials
is a separate polynomial theorem. Positive profiles and normalized positive
sequences are inverse parameterizations. Explicit ratio inequalities describe
the Hardy growth class and supply its already-proved finite endpoint result.
They do not impose or identify arithmetic data, and polynomial degrees alone
do not replace the full lower-coefficient recurrence equations.
-/

noncomputable section
namespace HilbertPolya.DeformedLeadingStiffness

open Finset
open HilbertPolya.ResponseJet
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.AntipodalMetricTransfer
open HilbertPolya.ConjugateAntipodalTransfer
open HilbertPolya.DeformedProjectorHardy
open HilbertPolya.DeformedBinomialBridge

/-- The reciprocal factorial/product sequence associated to a stiffness profile.
The name anticipates the separately established polynomial identification. -/
def leadingNewtonCoeff (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 / (((k + 1).factorial : ℝ) * ∏ j ∈ range k, s j)

@[simp] theorem leadingNewtonCoeff_zero (s : ℕ → ℝ) :
    leadingNewtonCoeff s 0 = 1 := by
  simp [leadingNewtonCoeff]

theorem leadingNewtonCoeff_one (s : ℕ → ℝ) :
    leadingNewtonCoeff s 1 = 1 / (2 * s 0) := by
  simp [leadingNewtonCoeff, Nat.factorial]

theorem leadingNewtonCoeff_two (s : ℕ → ℝ) :
    leadingNewtonCoeff s 2 = 1 / (6 * s 0 * s 1) := by
  simp [leadingNewtonCoeff, prod_range_succ, Nat.factorial]
  ring

/-- The product recurrence is valid even with total division at zero stiffness. -/
theorem leadingNewtonCoeff_succ (s : ℕ → ℝ) (k : ℕ) :
    leadingNewtonCoeff s (k + 1) =
      leadingNewtonCoeff s k / (((k : ℝ) + 2) * s k) := by
  unfold leadingNewtonCoeff
  rw [prod_range_succ, Nat.factorial_succ (k + 1)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem leadingNewtonCoeff_pos (s : ℕ → ℝ) (hs : ∀ d, 0 < s d) (k : ℕ) :
    0 < leadingNewtonCoeff s k := by
  unfold leadingNewtonCoeff
  apply div_pos zero_lt_one
  apply mul_pos
  · exact_mod_cast Nat.factorial_pos (k + 1)
  · apply prod_pos
    intro j _
    exact hs j

theorem leadingNewtonCoeff_ne_zero (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) (k : ℕ) :
    leadingNewtonCoeff s k ≠ 0 := by
  unfold leadingNewtonCoeff
  apply div_ne_zero one_ne_zero
  apply mul_ne_zero
  · exact_mod_cast Nat.factorial_ne_zero (k + 1)
  · exact prod_ne_zero_iff.mpr (fun j _ => hs j)

/-- Exact inverse recovery; no spectral parameter occurs in this formula. -/
theorem stiffness_from_leadingNewtonCoeff (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) (k : ℕ) :
    leadingNewtonCoeff s k / (((k : ℝ) + 2) * leadingNewtonCoeff s (k + 1)) = s k := by
  rw [leadingNewtonCoeff_succ]
  have hl := leadingNewtonCoeff_ne_zero s hs k
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  have hsk := hs k
  field_simp

/-- Consecutive scalar ratios define the candidate stiffness profile. -/
def inducedStiffness (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  α k / (((k : ℝ) + 2) * α (k + 1))

theorem inducedStiffness_pos (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (k : ℕ) :
    0 < inducedStiffness α k := by
  unfold inducedStiffness
  exact div_pos (hα k) (mul_pos (by positivity) (hα (k + 1)))

theorem inducedStiffness_leadingNewtonCoeff (s : ℕ → ℝ) (hs : ∀ d, s d ≠ 0) :
    inducedStiffness (leadingNewtonCoeff s) = s := by
  funext k
  exact stiffness_from_leadingNewtonCoeff s hs k

/-- Normalization is needed: multiplying every input scalar by one common
nonzero factor leaves its induced stiffness unchanged. -/
theorem leadingNewtonCoeff_inducedStiffness (α : ℕ → ℝ)
    (hα0 : α 0 = 1) (hα : ∀ k, α k ≠ 0) (k : ℕ) :
    leadingNewtonCoeff (inducedStiffness α) k = α k := by
  induction k with
  | zero => simpa using hα0.symm
  | succ k ih =>
    rw [leadingNewtonCoeff_succ, ih, inducedStiffness]
    have hk : (k : ℝ) + 2 ≠ 0 := by positivity
    have ha := hα k
    have hb := hα (k + 1)
    field_simp

/-- The normalized positive scalar data parameterize positive stiffness
profiles bijectively. This equivalence alone specifies no lower coefficients. -/
def positiveStiffnessEquiv :
    {s : ℕ → ℝ // ∀ d, 0 < s d} ≃
      {α : ℕ → ℝ // α 0 = 1 ∧ ∀ k, 0 < α k} where
  toFun s := ⟨leadingNewtonCoeff s.val,
    leadingNewtonCoeff_zero s.val, leadingNewtonCoeff_pos s.val s.property⟩
  invFun α := ⟨inducedStiffness α.val, inducedStiffness_pos α.val α.property.2⟩
  left_inv s := by
    apply Subtype.ext
    exact inducedStiffness_leadingNewtonCoeff s.val (fun d => ne_of_gt (s.property d))
  right_inv α := by
    apply Subtype.ext
    funext k
    exact leadingNewtonCoeff_inducedStiffness α.val α.property.1
      (fun d => ne_of_gt (α.property.2 d)) k

/-- The exact growth cone expressed by normalized positive scalar ratios. -/
theorem hardy_cone_iff_induced_ratios (α : ℕ → ℝ)
    (hα0 : α 0 = 1) (hα : ∀ k, 0 < α k) :
    (1 < inducedStiffness α 0 ∧
      ∀ k, 1 ≤ inducedStiffness α (k + 1) - inducedStiffness α k) ↔
    (α 1 < 1 / 2 ∧ ∀ k,
      1 ≤ α (k + 1) / (((k : ℝ) + 3) * α (k + 2)) -
        α k / (((k : ℝ) + 2) * α (k + 1))) := by
  have hbase : 1 < inducedStiffness α 0 ↔ α 1 < 1 / 2 := by
    simp only [inducedStiffness, Nat.cast_zero, zero_add, hα0]
    rw [lt_div_iff₀ (mul_pos (by norm_num) (hα 1))]
    constructor <;> intro h <;> linarith
  rw [hbase]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro k
  norm_num [inducedStiffness, Nat.cast_add, add_assoc]

/-- The same criterion for the reciprocal product sequence of a positive
profile. The inequalities are stated as exact ratios, not as a replacement
for the lower-coefficient Newton flux equations. -/
theorem hardy_cone_iff_leadingNewtonCoeff_turan (s : ℕ → ℝ)
    (hs : ∀ d, 0 < s d) :
    (1 < s 0 ∧ ∀ k, 1 ≤ s (k + 1) - s k) ↔
    (leadingNewtonCoeff s 1 < 1 / 2 ∧ ∀ k,
      1 ≤ leadingNewtonCoeff s (k + 1) /
          (((k : ℝ) + 3) * leadingNewtonCoeff s (k + 2)) -
        leadingNewtonCoeff s k /
          (((k : ℝ) + 2) * leadingNewtonCoeff s (k + 1))) := by
  have h := hardy_cone_iff_induced_ratios (leadingNewtonCoeff s)
    (leadingNewtonCoeff_zero s) (leadingNewtonCoeff_pos s hs)
  rw [inducedStiffness_leadingNewtonCoeff s (fun d => ne_of_gt (hs d))] at h
  exact h

/-- The zero-slope affine coefficients are exactly the scalar sequence times
a pure power. This is an identity of the existing explicitly defined functions. -/
theorem affineNewtonCoeff_at_zero_slope (σ₀ : ℝ) (μ : ℂ) (k : ℕ) :
    affineNewtonCoeff σ₀ 0 μ k =
      (leadingNewtonCoeff (affineStiffness σ₀ 0) k : ℂ) * μ ^ k := by
  rw [affineNewtonCoeff_eq_factorial_product]
  unfold leadingNewtonCoeff
  push_cast
  simp only [mul_zero, sub_zero, prod_const, card_range,
    mul_inv_rev, div_eq_mul_inv]
  ring

/-- Ratio conditions supply the explicit Hardy class, and thus locate the
zeros of this finite induced endpoint. No arithmetic zero admission is used. -/
theorem critical_line_of_inducedStiffness_zero (compact : Bool)
    (α : ℕ → ℝ) (hα1 : 0 < α 1) (hα0 : 2 * α 1 < α 0)
    (hstep : ∀ d,
      1 ≤ α (d + 1) / (((d : ℝ) + 3) * α (d + 2)) -
        α d / (((d : ℝ) + 2) * α (d + 1)))
    (N : ℕ) (z : ℂ)
    (hzero : deformedResponse (inducedStiffness α) (casimir z) (N + 1) = 0) :
    z.re = 1 / 2 ∧ z.im ≠ 0 ∧
      AdmitsPositiveEnergy (casimir z) ∧
      nativePullbackGram compact z 2 2 = nativePullbackGram compact z 0 0 ∧
      parameterFrame (partnerParam z) = parameterFrame z ∧
      antipodalSwap * conjMatrix (parameterFrame z) =
        parameterFrame z * antipodalSwap := by
  have hs0 : 1 < inducedStiffness α 0 := by
    unfold inducedStiffness
    simp only [Nat.cast_zero, zero_add]
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  have hstep' : ∀ d, 1 ≤ inducedStiffness α (d + 1) - inducedStiffness α d := by
    intro d
    unfold inducedStiffness
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 2 = 3 by norm_num] using hstep d
  exact critical_line_of_deformedResponse_zero compact
    (inducedStiffness α) hs0 hstep' N z hzero

end HilbertPolya.DeformedLeadingStiffness
