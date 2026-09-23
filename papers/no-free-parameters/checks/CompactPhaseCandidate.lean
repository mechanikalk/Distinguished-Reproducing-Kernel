/- Algebraic checks for the proposed compact-dual radial/phase flow.
The coordinate used here is u = rho_-^2 = rho_+^2/(1+rho_+^2).
The mate map is the determinant-frame reconstruction in
tex/dual-and-restricted-realizations.tex, with beta denoting its fixed
bivector coefficient. The metric factors come from g = 4 Re h.
These checks establish coefficient identities and the frame determinant;
they do not prove that exact closure selects this state evolution. -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace DRKPhaseCheck

noncomputable def mate (beta : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (-(beta * star v.2), beta * star v.1)

theorem mate_antilinear (beta d : ℂ) (v : ℂ × ℂ) :
    mate beta (d • v) = star d • mate beta v := by
  apply Prod.ext <;> simp [mate, star_mul, mul_comm, mul_left_comm]

theorem fixed_determinant_phase_rate (beta : ℂ) (u : ℝ) (v : ℂ × ℂ) :
    mate beta ((-Complex.I * (u : ℂ) / 3) • v) =
      (Complex.I * (u : ℂ) / 3) • mate beta v := by
  rw [mate_antilinear]
  simp

/-- Transporting the determinant with the U(2) action changes the phase law. -/
theorem transported_determinant_phase (beta d : ℂ) (v : ℂ × ℂ)
    (hd : d * star d = 1) :
    mate (d ^ 2 * beta) (d • v) = d • mate beta v := by
  have hc : star d * d ^ 2 = d := by
    calc
      star d * d ^ 2 = d * (d * star d) := by ring
      _ = d := by rw [hd, mul_one]
  calc
    mate (d ^ 2 * beta) (d • v) = (star d * d ^ 2) • mate beta v := by
      apply Prod.ext <;> simp [mate, star_mul, mul_comm, mul_left_comm, mul_assoc]
    _ = _ := by rw [hc]

/-- The fixed-anchor frame lift has weights (0,-1,+1), not (2,-1,-1). -/
theorem frame_rotation_det_one (d : ℂ) (hd : d * star d = 1) :
    (Matrix.diagonal ![1, d, star d]).det = 1 := by
  simpa [Matrix.det_diagonal, Fin.prod_univ_three] using hd

theorem centered_projector_tangent_weight : (-1 / 3 : ℂ) - 2 / 3 = -1 := by
  norm_num

/-- The kernel metric g = 4 Re h_FS gives grad u = rho/2 radially,
where u = rho^2/(1+rho^2). -/
theorem compact_moment_gradient (rho : ℝ) :
    ((1 + rho ^ 2) ^ 2 / 4) * (2 * rho / (1 + rho ^ 2) ^ 2) = rho / 2 := by
  have h : 1 + rho ^ 2 ≠ 0 := by positivity
  field_simp [h]
  ring

theorem compact_half_gradient_logistic (rho : ℝ) :
    (2 * rho / (1 + rho ^ 2) ^ 2) * (rho / 4) =
      (1 / 2) * (rho ^ 2 / (1 + rho ^ 2)) *
        (1 - rho ^ 2 / (1 + rho ^ 2)) := by
  have h : 1 + rho ^ 2 ≠ 0 := by positivity
  field_simp [h]
  ring

/-- H(u) = -u^2/3 gives the proposed angular coefficient through J grad H. -/
theorem compact_hamiltonian_phase (u rho : ℝ) :
    (-2 * u / 3) * (rho / 2) = -u * rho / 3 := by ring

/-- The existing E/3 gradient has a different compact radial rate. -/
theorem compact_contrast_gradient_rate (rho : ℝ) :
    (2 * rho / (1 + rho ^ 2) ^ 2) * ((1 + rho ^ 2) * rho / 4) =
      (1 / 2) * (rho ^ 2 / (1 + rho ^ 2)) := by
  have h : 1 + rho ^ 2 ≠ 0 := by positivity
  field_simp [h]
  ring

/-- On CH2, grad(E/3) gives the same logistic equation with u = rho^2. -/
theorem noncompact_normalized_contrast_rate (rho : ℝ) :
    (2 * rho) * ((1 - rho ^ 2) * rho / 4) =
      (1 / 2) * rho ^ 2 * (1 - rho ^ 2) := by ring

/-- Equal contrast sends u to the compact squared affine radius u/(1-u). -/
theorem matched_dual_radial_flow (u : ℝ) (hu : u < 1) :
    (1 / (1 - u) ^ 2) * ((1 / 2) * u * (1 - u)) =
      (1 / 2) * (u / (1 - u)) := by
  have h : 1 - u ≠ 0 := by linarith
  field_simp [h]

end DRKPhaseCheck

#print axioms DRKPhaseCheck.mate_antilinear
#print axioms DRKPhaseCheck.fixed_determinant_phase_rate
#print axioms DRKPhaseCheck.transported_determinant_phase
#print axioms DRKPhaseCheck.frame_rotation_det_one
#print axioms DRKPhaseCheck.compact_half_gradient_logistic
#print axioms DRKPhaseCheck.compact_contrast_gradient_rate
#print axioms DRKPhaseCheck.noncompact_normalized_contrast_rate
#print axioms DRKPhaseCheck.matched_dual_radial_flow
