import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Conditional exclusion by the imaginary part of an approximate eigenvalue.

The operator has an explicit complex-linear submodule domain.  Its symmetry
is a supplied hypothesis on that domain, not a conclusion about a proposed
arithmetic operator.  No density, closedness, self-adjointness, compactness,
or arithmetic realization is postulated.  Symmetry is already enough for
this necessary estimate.  The file is outside the active Drk import graph.
-/

noncomputable section
namespace Drk.Exploration.SpectralExclusion

open scoped InnerProductSpace Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Vector form of the estimate. Its explicit supplier is reality of the
quadratic form at this vector. -/
theorem residual_bound_of_real_inner (v w : E) (z : ℂ)
    (hreal : (inner ℂ v w).im = 0) :
    |z.im| * ‖v‖ ≤ ‖w - z • v‖ := by
  have him : (inner ℂ v (w - z • v)).im = -z.im * ‖v‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [pow_two, Complex.sub_im, Complex.mul_re, Complex.mul_im, hreal]
  have habs : |(inner ℂ v (w - z • v)).im| = |z.im| * ‖v‖ ^ 2 := by
    simp only [him, abs_mul, abs_neg, abs_pow, abs_norm]
  have h := (Complex.abs_im_le_norm (inner ℂ v (w - z • v))).trans
    (norm_inner_le_norm v (w - z • v))
  rw [habs] at h
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply (mul_le_mul_iff_of_pos_right hvpos).mp
  calc
    |z.im| * ‖v‖ * ‖v‖ = |z.im| * ‖v‖ ^ 2 := by ring
    _ ≤ ‖v‖ * ‖w - z • v‖ := h
    _ = ‖w - z • v‖ * ‖v‖ := mul_comm _ _

/-- Symmetry on the specified domain; the range need not lie in the domain. -/
def SymmetricOn (D : Submodule ℂ E) (H : D →ₗ[ℂ] E) : Prop :=
  ∀ v w : D, inner ℂ (H v) (w : E) = inner ℂ (v : E) (H w)

theorem SymmetricOn.inner_self_real {D : Submodule ℂ E} {H : D →ₗ[ℂ] E}
    (hH : SymmetricOn D H) (v : D) : (inner ℂ (v : E) (H v)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  calc
    starRingEnd ℂ (inner ℂ (v : E) (H v)) = inner ℂ (H v) (v : E) :=
      inner_conj_symm _ _
    _ = inner ℂ (v : E) (H v) := hH v v

/-- The exclusion estimate for a possibly unbounded operator, with domain
membership encoded in the type of the tested vector. -/
theorem SymmetricOn.residual_bound {D : Submodule ℂ E} {H : D →ₗ[ℂ] E}
    (hH : SymmetricOn D H) (z : ℂ) (v : D) :
    |z.im| * ‖(v : E)‖ ≤ ‖H v - z • (v : E)‖ :=
  residual_bound_of_real_inner _ _ _ (hH.inner_self_real v)

/-- Exact nonzero eigenstates have real parameter. -/
theorem SymmetricOn.eigenparameter_real {D : Submodule ℂ E} {H : D →ₗ[ℂ] E}
    (hH : SymmetricOn D H) (z : ℂ) (v : D) (hv : (v : E) ≠ 0)
    (heigen : H v = z • (v : E)) : z.im = 0 := by
  have h := hH.residual_bound z v
  rw [heigen, sub_self, norm_zero] at h
  have hvpos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hv
  have hz : |z.im| = 0 := by nlinarith [abs_nonneg z.im]
  exact abs_eq_zero.mp hz

/-- Normalized approximate eigenstates also force a real parameter.
This is conditional on one fixed operator and domain throughout the sequence. -/
theorem SymmetricOn.approximate_eigenparameter_real
    {D : Submodule ℂ E} {H : D →ₗ[ℂ] E} (hH : SymmetricOn D H)
    (z : ℂ) (v : ℕ → D) (hnorm : ∀ n, ‖(v n : E)‖ = 1)
    (hres : Tendsto (fun n => ‖H (v n) - z • (v n : E)‖) atTop (𝓝 0)) :
    z.im = 0 := by
  have hbound (n : ℕ) : |z.im| ≤ ‖H (v n) - z • (v n : E)‖ := by
    simpa [hnorm n] using hH.residual_bound z (v n)
  have hz : |z.im| ≤ 0 := ge_of_tendsto' hres hbound
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

/-- Parameter corresponding to rho = beta + i gamma. -/
def ordinateParameter (rho : ℂ) : ℂ := -Complex.I * (rho - (1 / 2 : ℂ))

theorem ordinateParameter_im (rho : ℂ) :
    (ordinateParameter rho).im = -(rho.re - 1 / 2) := by
  simp [ordinateParameter, Complex.mul_im]

/-- The exact quantitative off-critical-line obstruction. -/
theorem SymmetricOn.critical_line_residual_bound
    {D : Submodule ℂ E} {H : D →ₗ[ℂ] E} (hH : SymmetricOn D H)
    (rho : ℂ) (v : D) :
    |rho.re - 1 / 2| * ‖(v : E)‖ ≤ ‖H v - ordinateParameter rho • (v : E)‖ := by
  simpa only [ordinateParameter_im, abs_neg] using
    hH.residual_bound (ordinateParameter rho) v

/-- The missing arithmetic obligation is the production of these states
from a zero; there is deliberately no zero hypothesis or zero axiom here. -/
theorem SymmetricOn.critical_line_of_approximate_states
    {D : Submodule ℂ E} {H : D →ₗ[ℂ] E} (hH : SymmetricOn D H)
    (rho : ℂ) (v : ℕ → D) (hnorm : ∀ n, ‖(v n : E)‖ = 1)
    (hres : Tendsto (fun n => ‖H (v n) - ordinateParameter rho • (v n : E)‖)
      atTop (𝓝 0)) : rho.re = 1 / 2 := by
  have hz := hH.approximate_eigenparameter_real (ordinateParameter rho) v hnorm hres
  rw [ordinateParameter_im] at hz
  linarith

/-- The radial Casimir normalization from the supplied dual-pair manuscript. -/
theorem casimir_parameter_im (rho : ℂ) :
    (4 * rho * (rho - 1)).im = 8 * rho.im * (rho.re - 1 / 2) := by
  simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

theorem critical_line_of_real_casimir (rho : ℂ) (him : rho.im ≠ 0)
    (hreal : (4 * rho * (rho - 1)).im = 0) : rho.re = 1 / 2 := by
  rw [casimir_parameter_im] at hreal
  have hfactor : 8 * rho.im ≠ 0 := mul_ne_zero (by norm_num) him
  have h := (mul_eq_zero.mp hreal).resolve_left hfactor
  linarith

/-- A bounded inverse into the actual domain converts a pencil residual
into an operator residual. The right-inverse identity is explicit, and
does not assert that an arithmetic determinant supplies this pencil. -/
theorem resolvent_pencil_residual (D : Submodule ℂ E) (H : D →ₗ[ℂ] E)
    (R : E →L[ℂ] D) (lambda0 : ℂ)
    (hR : ∀ u : E, H (R u) - lambda0 • (R u : E) = u)
    (lambda : ℂ) (u : E) :
    H (R u) - lambda • (R u : E) = u - (lambda - lambda0) • (R u : E) := by
  calc
    H (R u) - lambda • (R u : E) =
        (H (R u) - lambda0 • (R u : E)) -
          (lambda • (R u : E) - lambda0 • (R u : E)) :=
      (sub_sub_sub_cancel_right _ _ _).symm
    _ = u - (lambda - lambda0) • (R u : E) := by rw [hR u, sub_smul]

#print axioms residual_bound_of_real_inner
#print axioms SymmetricOn.residual_bound
#print axioms SymmetricOn.eigenparameter_real
#print axioms SymmetricOn.approximate_eigenparameter_real
#print axioms SymmetricOn.critical_line_residual_bound
#print axioms SymmetricOn.critical_line_of_approximate_states
#print axioms casimir_parameter_im
#print axioms critical_line_of_real_casimir
#print axioms resolvent_pencil_residual

end Drk.Exploration.SpectralExclusion
