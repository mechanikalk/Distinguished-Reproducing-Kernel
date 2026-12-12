import Drk.Papers.NoFreeParameters.ConnectedScalarTransport
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.ConnectedScalarTransport

private def positiveScale (t : ℝ) : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := Real.exp t • z
  invFun z := (Real.exp t)⁻¹ • z
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := smul_add _ _ _
  map_smul' a z := smul_comm (Real.exp t) a z

-- The connected argument does not require isometric carrier maps: this
-- continuous nonconstant family scales every ordinary norm by exp(t).
example : ∀ t : ℝ, ∀ a z : ℂ, positiveScale t (a • z) = a • positiveScale t z := by
  apply linear_of_connected positiveScale
    (fun z => by
      change Continuous (fun t : ℝ => Real.exp t • z)
      simpa only [Complex.real_smul] using
        (Complex.continuous_ofReal.comp Real.continuous_exp).mul (continuous_const (y := z)))
    (fun t => Or.inl (fun a z => smul_comm (Real.exp t) a z)) 0
  intro a z
  exact smul_comm (Real.exp 0) a z

-- A continuous semilinear family cannot join identity to conjugation.
example (A : ℝ → ℂ ≃ₗ[ℝ] ℂ)
    (hc : ∀ z, Continuous (fun t => A t z))
    (hs : ∀ t, (∀ a : ℂ, ∀ z, A t (a • z) = a • A t z) ∨
      (∀ a : ℂ, ∀ z, A t (a • z) = star a • A t z))
    (h0 : A 0 = LinearEquiv.refl ℝ ℂ)
    (h1 : A 1 = Complex.conjCLE.toLinearEquiv) : False := by
  have h := linear_of_connected A hc hs 0 (by intro a z; simp [h0])
    1 Complex.I 1
  rw [h1] at h
  have hi := congrArg Complex.im h
  norm_num at hi

-- A constant conjugating family is perfectly continuous. The initial
-- positive scalar law is essential, not a consequence of connectedness.
example : ∃ A : ℝ → ℂ ≃ₗ[ℝ] ℂ,
    (∀ z, Continuous (fun t => A t z)) ∧
    (∀ t, ∀ a z : ℂ, A t (a • z) = star a • A t z) ∧
    A 0 Complex.I = -Complex.I := by
  refine ⟨fun _ => Complex.conjCLE.toLinearEquiv,
    fun _ => continuous_const, ?_, ?_⟩
  · intro t a z
    simp
  · simp

-- Disconnected parameter components can carry the two orientations.
-- This does not contradict the preconnected hypothesis of the theorem.
example : ∃ A : ℤ → ℂ ≃ₗ[ℝ] ℂ,
    (∀ z, Continuous (fun t => A t z)) ∧
    (∀ t, (∀ a : ℂ, ∀ z, A t (a • z) = a • A t z) ∨
      (∀ a : ℂ, ∀ z, A t (a • z) = star a • A t z)) ∧
    A 0 Complex.I = Complex.I ∧ A 1 Complex.I = -Complex.I := by
  let A : ℤ → ℂ ≃ₗ[ℝ] ℂ := fun n =>
    if n = 0 then LinearEquiv.refl ℝ ℂ else Complex.conjCLE.toLinearEquiv
  refine ⟨A, fun _ => continuous_of_discreteTopology, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · left
      intro a z
      simp [A, ht]
    · right
      intro a z
      simp [A, ht]
  · simp [A]
  · simp [A]

#print axioms linear_of_connected
