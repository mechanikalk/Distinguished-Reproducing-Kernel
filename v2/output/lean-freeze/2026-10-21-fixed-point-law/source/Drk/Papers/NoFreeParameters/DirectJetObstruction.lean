import Drk.Papers.NoFreeParameters.KernelJetGenerator

/-!
A direct obstruction in every complex dimension greater than two. The full
intrinsic tangent generator retains its trace correction. For any proposed
common nonzero scalar square, one first kernel jet has a nonzero residual at
one evaluation point. No finite return, determinant, covariance, C7, or
nonzero-generator hypothesis is used.

This is a quadratic jet residual, not an asserted defect in the kernel output
of a DRK event. Connecting this residual to a constraint of the actual joint
reproductive construction remains a separate calculation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.DirectJetObstruction

open CommutatorSelection KernelJetCarrier KernelJetGenerator

local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ

/-- A full tangent commutator cannot have a common nonzero scalar square in
complex dimension greater than two. The trace correction is retained. -/
-- Review role: ALTERNATIVE | DirectJetObstruction.matrix_quadratic_failure
theorem matrix_quadratic_failure {m : ℕ} (u v : Fin (m + 3) → ℂ)
    (c : ℂ) (hc : c ≠ 0) :
    tangentGenerator u v * tangentGenerator u v ≠ c • 1 := by
  intro hquad
  have hdim := QuadraticCommutatorSelection.dimension_le_two u v c hc hquad
  simp only [Fintype.card_fin] at hdim
  omega

/-- Failure of the common quadratic is visible in one first-jet direction
at one evaluated point. Neither the direction nor the point is required to
be an admitted whole state. -/
-- Review role: ALTERNATIVE | DirectJetObstruction.exists_jet_quadratic_residual
theorem exists_jet_quadratic_residual {m : ℕ} (p : ℕ) (hp : p ≠ 0)
    (u v : Fin (m + 3) → ℂ) (c : ℝ) (hc : c ≠ 0) :
    ∃ x z : Fin (m + 3) → ℂ,
      generator (tangentGenerator u v)
        (generator (tangentGenerator u v) (jet p x)) z -
          (c • jet p x) z ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hquad : ∀ x, generator (tangentGenerator u v)
      (generator (tangentGenerator u v) (jet p x)) = c • jet p x := by
    intro x
    funext z
    exact sub_eq_zero.mp (h x z)
  exact matrix_quadratic_failure u v (c : ℂ) (by exact_mod_cast hc)
    (matrix_quadratic_of_jet_quadratic p hp _ c hquad)

/-- The canonical kernel degree is n+1. Both signed kernels have this same
first jet, so the existential obstruction applies to either sign. -/
-- Review role: ALTERNATIVE | DirectJetObstruction.exists_canonical_jet_quadratic_residual
theorem exists_canonical_jet_quadratic_residual {m : ℕ}
    (u v : Fin (m + 3) → ℂ) (c : ℝ) (hc : c ≠ 0) :
    ∃ x z : Fin (m + 3) → ℂ,
      generator (tangentGenerator u v)
        (generator (tangentGenerator u v) (jet (m + 4) x)) z -
          (c • jet (m + 4) x) z ≠ 0 :=
  exists_jet_quadratic_residual (m + 4) (by omega) u v c hc

/-- One residual is visible inside every positive-radius ball for the coordinate
sup norm, hence arbitrarily close to the chart origin. Only the evaluation
point is rescaled; this makes no claim about state admission. -/
-- Review role: ALTERNATIVE | DirectJetObstruction.exists_local_jet_quadratic_residual
theorem exists_local_jet_quadratic_residual {m : ℕ} (p : ℕ) (hp : p ≠ 0)
    (u v : Fin (m + 3) → ℂ) (c : ℝ) (hc : c ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x z : Fin (m + 3) → ℂ, ‖z‖ < ε ∧
      generator (tangentGenerator u v)
        (generator (tangentGenerator u v) (jet p x)) z -
          (c • jet p x) z ≠ 0 := by
  obtain ⟨x, z, hne⟩ := exists_jet_quadratic_residual p hp u v c hc
  let f : (Fin (m + 3) → ℂ) → ℂ := fun z =>
    generator (tangentGenerator u v)
      (generator (tangentGenerator u v) (jet p x)) z - (c • jet p x) z
  have hjet (w z : Fin (m + 3) → ℂ) (r : ℝ) :
      jet p w (r • z) = r • jet p w z := by
    simp [jet, overlap, Complex.real_smul, Finset.mul_sum, mul_assoc, mul_left_comm]
  have hscale (r : ℝ) (z : Fin (m + 3) → ℂ) : f (r • z) = r • f z := by
    simp only [f, generator_intertwines_jet, Pi.smul_apply, hjet, smul_sub,
      smul_comm c r]
  let r : ℝ := ε / (‖z‖ + 1)
  have hden : 0 < ‖z‖ + 1 := by positivity
  have hr : 0 < r := div_pos hε hden
  have heq : r * (‖z‖ + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  have hnorm : ‖r • z‖ < ε := by
    have hsm : r • z = (r : ℂ) • z := by
      ext i
      simp [Complex.real_smul]
    rw [hsm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  refine ⟨x, r • z, hnorm, ?_⟩
  change f (r • z) ≠ 0
  rw [hscale]
  exact smul_ne_zero (ne_of_gt hr) hne

end Drk.FPL.DirectJetObstruction
