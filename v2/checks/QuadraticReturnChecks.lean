import Drk.Papers.NoFreeParameters.QuadraticEuler
import Mathlib.Algebra.Algebra.Prod

/-!
Concrete checks of the conditional return theorem. None of these scalar or
module models is asserted to be a full DRK whole-state realization.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.QuadraticReturn

private def twicePhase : ℂ := 2 * Complex.I

private theorem twicePhase_generates : Algebra.adjoin ℝ {twicePhase} = ⊤ := by
  apply top_unique
  rw [← Complex.adjoin_I]
  apply Algebra.adjoin_le
  intro z hz
  have hzI : z = Complex.I := Set.mem_singleton_iff.mp hz
  rw [hzI]
  have hQ : twicePhase ∈ Algebra.adjoin ℝ {twicePhase} := Algebra.subset_adjoin (by simp)
  have h := (Algebra.adjoin ℝ {twicePhase}).smul_mem hQ (1 / 2 : ℝ)
  simpa [twicePhase, Complex.real_smul] using h

private theorem twicePhase_returns : NormedSpace.exp (Real.pi • twicePhase) = 1 := by
  rw [← Complex.exp_eq_exp_ℂ]
  change Complex.exp ((Real.pi : ℂ) * (2 * Complex.I)) = 1
  rw [show (Real.pi : ℂ) * (2 * Complex.I) = 2 * Real.pi * Complex.I by ring]
  exact Complex.exp_two_pi_mul_I

-- Exercise the full classification and C7 implication at frequency 2;
-- no complex-structure conclusion is supplied to this theorem invocation.
example : ∃ w : ℝ, 0 < w ∧ ∃ e : ℂ ≃ₐ[ℝ] ℂ,
    e twicePhase = (w : ℂ) * Complex.I ∧
    twicePhase ^ 2 = (-(w ^ 2)) • (1 : ℂ) ∧
    normalizedGenerator twicePhase w ^ 2 = -(1 : ℂ) ∧
    NormedSpace.exp ((Real.pi / w) • twicePhase) + 1 = 0 ∧
    NormedSpace.exp (Real.pi • normalizedGenerator twicePhase w) + 1 = 0 ∧
    (letI := complexModule (E := ℂ) e; Module.finrank ℂ ℂ = 1) := by
  apply joint_scalar_horizontal_restriction twicePhase Complex.finrank_real_complex
    twicePhase_generates Real.pi_pos twicePhase_returns (1 : ℂ) one_ne_zero
  intro z
  exact ⟨z, mul_one z⟩

-- The raw period changes with frequency: the least full return is π,
-- and the exact half-return is at π/2 for Q=2i.
example : NormedSpace.exp ((Real.pi / 2) • twicePhase) + 1 = 0 :=
  half_return twicePhase (by norm_num : (0 : ℝ) < 2) (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) rfl

example {t : ℝ} (ht : 0 < t) (h : NormedSpace.exp (t • twicePhase) = 1) :
    Real.pi ≤ t := by
  have hleast := least_positive_return twicePhase (by norm_num : (0 : ℝ) < 2)
    (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) rfl ht h
  linarith

-- Periodicity excludes the real split generator (1,-1).
example {t : ℝ} (ht : 0 < t) :
    NormedSpace.exp (t • ((1, -1) : ℝ × ℝ)) ≠ 1 := by
  intro h
  have hz := real_character_generator_zero ((1, -1) : ℝ × ℝ) ht h
    (AlgHom.fst ℝ ℝ ℝ)
  norm_num at hz

-- Two complex coordinates survive scalar phase rotation, but cannot be
-- exhausted by the scalar orbit of the vector (1,0).
example : ¬ ∀ v : ℂ × ℂ, ∃ a : ℂ, a • ((1, 0) : ℂ × ℂ) = v := by
  intro h
  obtain ⟨a, ha⟩ := h (0, 1)
  have hs := congrArg Prod.snd ha
  simp at hs

-- The derived complex action agrees with the existing real action.
example (r : ℝ) (z : ℂ) :
    letI := complexModule (E := ℂ) (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ)
    (r : ℂ) • z = r • z :=
  complex_action_extends_real (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) r z

#print axioms generator_independent
#print axioms generator_spans
#print axioms exists_quadratic_relation
#print axioms presentationEquiv
#print axioms presentationEquiv_generator
#print axioms exists_character
#print axioms exp_of_square_zero
#print axioms real_character_generator_zero
#print axioms real_root_zero
#print axioms discriminant_negative
#print axioms coefficients_of_periodic_return
#print axioms complex_classification_of_negative_relation
#print axioms complex_classification
#print axioms normalized_image
#print axioms generator_square
#print axioms normalized_square
#print axioms map_return_flow
#print axioms return_flow_formula
#print axioms half_return
#print axioms normalized_half_return
#print axioms return_iff_integer_turn
#print axioms full_return
#print axioms least_positive_return
#print axioms flow_periodic
#print axioms complex_action_extends_real
#print axioms cyclicEquiv
#print axioms cyclic_complex_dimension
#print axioms dimension_two_of_cyclic_response
#print axioms joint_scalar_horizontal_restriction
