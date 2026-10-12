import Drk.Papers.NoFreeParameters.CubicTransitionNoExtension

noncomputable section
open unitInterval Topology
open Drk.FPL.CubicTransitionNoExtension
open Drk.FPL.QuaternionicPhaseCharacter Drk.FPL.QuaternionicPhaseEmbedding

-- The obstruction applies to the inverse cubic coefficient required by a
-- real rank-two chart transition, just as to the positive cubic weight.
example (g : PhaseGroup → ℂ) (hc : Continuous g) (hn : ∀ q, g q ≠ 0)
    (h : ∀ t : ℝ,
      g (circleEmbedding (Drk.FPL.ActualPhaseCharacter.realPhase t)) =
        Complex.exp (((-3 * t : ℝ) : ℂ) * Complex.I)) : False := by
  apply no_nonzero_circle_weight (-3) (by norm_num) g hc hn
  intro t
  simpa using h t

-- The positive cubic law is obstructed by the same actual quaternionic
-- circle, without requiring g to be a character or a homomorphism.
example (g : PhaseGroup → ℂ) (hc : Continuous g) (hn : ∀ q, g q ≠ 0)
    (h : ∀ t : ℝ,
      g (circleEmbedding (Drk.FPL.ActualPhaseCharacter.realPhase t)) =
        Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I)) : False := by
  exact no_nonzero_circle_weight 3 (by norm_num) g hc hn h

-- Zero weight really does extend. No theorem silently excludes constant
-- transitions just from existence of the quaternionic circle contraction.
example : ∃ g : PhaseGroup → ℂ, Continuous g ∧ (∀ q, g q ≠ 0) ∧
    ∀ t : ℝ, g (circleEmbedding (Drk.FPL.ActualPhaseCharacter.realPhase t)) =
      Complex.exp (((0 * t : ℝ) : ℂ) * Complex.I) := by
  exact ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero, by simp⟩

private def cubicFilling (p : unitInterval × unitInterval) : ℂ :=
  (1 - (p.1 : ℂ)) * Complex.exp (((6 * Real.pi : ℝ) : ℂ) * Complex.I * (p.2 : ℂ)) +
    (p.1 : ℂ)

-- A genuine closed contraction exists if zero is allowed. This explicit
-- filling hits zero halfway across its radius, at boundary angle π.
example : Continuous cubicFilling ∧
    (∀ s : unitInterval, cubicFilling (0, s) =
      Complex.exp (((6 * Real.pi : ℝ) : ℂ) * Complex.I * (s : ℂ))) ∧
    (∀ s : unitInterval, cubicFilling (1, s) = 1) ∧
    (∀ t : unitInterval, cubicFilling (t, 1) = cubicFilling (t, 0)) ∧
    ∃ p, cubicFilling p = 0 := by
  refine ⟨by unfold cubicFilling; fun_prop, ?_, ?_, ?_, ?_⟩
  · intro s
    simp [cubicFilling]
  · intro s
    simp [cubicFilling]
  · intro t
    have h : Complex.exp (((6 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I 3 using 2
      push_cast
      ring
    push_cast at h
    simp [cubicFilling, h]
  · refine ⟨(⟨1 / 2, by constructor <;> norm_num⟩,
      ⟨1 / 6, by constructor <;> norm_num⟩), ?_⟩
    have h : Complex.exp (((6 * Real.pi : ℝ) : ℂ) * Complex.I * (1 / 6 : ℂ)) = -1 := by
      convert Complex.exp_pi_mul_I using 2
      push_cast
      ring
    push_cast at h
    norm_num [cubicFilling, h]

-- Forgetting loop closedness would be invalid: these exponential curves
-- contract continuously through nonzero values, but their endpoints separate.
example : ∃ F : unitInterval × unitInterval → ℂ,
    Continuous F ∧ (∀ p, F p ≠ 0) ∧
      (∀ s, F (0, s) = Complex.exp ((s : ℂ) * Complex.I)) ∧
      (∀ s, F (1, s) = F (1, 0)) := by
  refine ⟨fun p => Complex.exp ((1 - (p.1 : ℂ)) * (p.2 : ℂ) * Complex.I),
    by fun_prop, fun _ => Complex.exp_ne_zero _, ?_, ?_⟩
  · intro s
    simp
  · intro s
    simp

-- The generic logarithmic increment calculation includes negative periods;
-- its proof does not depend on a positivity choice for the orientation.
example (F : unitInterval × unitInterval → ℂ) (hc : Continuous F)
    (hn : ∀ p, F p ≠ 0)
    (hs : ∀ s : unitInterval, F (0, s) = Complex.exp ((s : ℂ) * (-Complex.I)))
    (hf : ∀ s : unitInterval, F (1, s) = F (1, 0))
    (hl : ∀ t : unitInterval, F (t, 1) = F (t, 0)) : False := by
  exact no_nonzero_period_homotopy (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
    F hc hn hs hf hl

#print axioms no_nonzero_period_homotopy
#print axioms no_nonzero_cubic_homotopy
#print axioms no_nonzero_circle_weight
