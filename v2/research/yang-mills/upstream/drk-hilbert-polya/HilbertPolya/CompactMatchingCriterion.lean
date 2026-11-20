import HilbertPolya.CompactReturnSpectrum

/-!
The spectral matching condition of the actual compact cubic section return.

The operator is the inverse quarter pullback in label eigen-coordinates,
already calculated on the full kernel-generated ten-dimensional carrier.
A spectral parameter is introduced only as the multiplier in the equation
`sectionQuarter f = lambda • f`.  No transform or arithmetic factor is chosen.
The determinant vanishes exactly when this equation has a nonzero section.
-/

noncomputable section
namespace HilbertPolya.CompactMatchingCriterion

open Drk.FPL.CompactCubicSections HilbertPolya.CompactReturnSpectrum Matrix

/-- Nonzero section matching for one actual return, in label eigen-coordinates. -/
def Matches (lambda : ℂ) : Prop :=
  ∃ f : sectionSpace, f ≠ 0 ∧ sectionQuarter f = lambda • f

/-- The matching determinant on all ten kernel-generated cubic sections. -/
def matchingFunction (lambda : ℂ) : ℂ :=
  (lambda • (1 : Matrix (Fin 10) (Fin 10) ℂ) - quarterMatrix).det

theorem matchingFunction_formula (lambda : ℂ) :
    matchingFunction lambda = (lambda ^ 2 - 1) ^ 2 * (lambda ^ 2 + 1) ^ 3 :=
  quarter_characteristic lambda

theorem matchingFunction_product (lambda : ℂ) :
    matchingFunction lambda = ∏ j : Fin 10, (lambda - quarterPhase j) := by
  have hd : lambda • (1 : Matrix (Fin 10) (Fin 10) ℂ) - quarterMatrix =
      Matrix.diagonal (fun j => lambda - quarterPhase j) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [quarterMatrix]
    · simp [quarterMatrix, hij]
  rw [matchingFunction, hd, Matrix.det_diagonal]

theorem matches_iff_phase (lambda : ℂ) :
    Matches lambda ↔ ∃ j : Fin 10, lambda = quarterPhase j := by
  constructor
  · rintro ⟨f, hf, hmatch⟩
    obtain ⟨c, rfl⟩ := coordinateEquiv.surjective f
    have hc : c ≠ 0 := by
      intro h
      exact hf (by simp [h])
    obtain ⟨j, hj⟩ : ∃ j : Fin 10, c j ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    rw [sectionQuarter_on_coefficients, ← map_smul] at hmatch
    have he := congrFun (coordinateEquiv.injective hmatch) j
    change quarterPhase j * c j = lambda * c j at he
    exact ⟨j, (mul_right_cancel₀ hj he).symm⟩
  · rintro ⟨j, rfl⟩
    let c : Fin 10 → ℂ := Pi.single j 1
    refine ⟨coordinateEquiv c, ?_, ?_⟩
    · intro h
      have hc : c = 0 := coordinateEquiv.injective (by simpa using h)
      have hj := congrFun hc j
      simp [c] at hj
    · rw [sectionQuarter_on_coefficients, ← map_smul]
      congr 1
      ext k
      by_cases hkj : k = j
      · subst k
        simp [coefficientQuarter, c]
      · simp [coefficientQuarter, c, hkj]

/-- Vanishing is necessary and sufficient for nonzero reproductive eigenmatching. -/
theorem matches_iff_matchingFunction_zero (lambda : ℂ) :
    Matches lambda ↔ matchingFunction lambda = 0 := by
  rw [matches_iff_phase, matchingFunction_product, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]

theorem matchingFunction_zero_iff_fourth (lambda : ℂ) :
    matchingFunction lambda = 0 ↔ lambda ^ 4 = 1 := by
  rw [matchingFunction_formula]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · have hsq : lambda ^ 2 - 1 = 0 := eq_zero_of_pow_eq_zero h
      calc
        lambda ^ 4 = (lambda ^ 2 - 1) * (lambda ^ 2 + 1) + 1 := by ring
        _ = 1 := by rw [hsq]; ring
    · have hsq : lambda ^ 2 + 1 = 0 := eq_zero_of_pow_eq_zero h
      calc
        lambda ^ 4 = (lambda ^ 2 - 1) * (lambda ^ 2 + 1) + 1 := by ring
        _ = 1 := by rw [hsq]; ring
  · intro h
    have hp : (lambda ^ 2 - 1) * (lambda ^ 2 + 1) = 0 := by
      calc
        _ = lambda ^ 4 - 1 := by ring
        _ = 0 := by rw [h]; ring
    rcases mul_eq_zero.mp hp with hleft | hright
    · rw [hleft]; norm_num
    · rw [hright]; norm_num

theorem matches_iff_fourth (lambda : ℂ) :
    Matches lambda ↔ lambda ^ 4 = 1 :=
  (matches_iff_matchingFunction_zero lambda).trans
    (matchingFunction_zero_iff_fourth lambda)

/-- This matching condition is on functions under the calculated pullback,
not merely on a matrix with the same characteristic polynomial. -/
theorem matches_iff_actual_pullback (lambda : ℂ) :
    Matches lambda ↔ ∃ f : sectionSpace, f ≠ 0 ∧
      ∀ z : Vec, (f : Vec → ℂ) (quarterInverse z) = lambda * (f : Vec → ℂ) z := by
  constructor
  · rintro ⟨f, hf, hmatch⟩
    refine ⟨f, hf, ?_⟩
    intro z
    rw [← sectionQuarter_actual_pullback, hmatch]
    rfl
  · rintro ⟨f, hf, hmatch⟩
    refine ⟨f, hf, ?_⟩
    apply Subtype.ext
    funext z
    rw [sectionQuarter_actual_pullback]
    exact hmatch z

theorem actual_pullback_matching_iff_vanishing (lambda : ℂ) :
    (∃ f : sectionSpace, f ≠ 0 ∧
      ∀ z : Vec, (f : Vec → ℂ) (quarterInverse z) = lambda * (f : Vec → ℂ) z) ↔
      matchingFunction lambda = 0 :=
  (matches_iff_actual_pullback lambda).symm.trans
    (matches_iff_matchingFunction_zero lambda)

end HilbertPolya.CompactMatchingCriterion
