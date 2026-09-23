import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.FredholmAlternative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The monograph's characteristic resolvent route, in a Hilbert realization.
The Fredholm alternative supplies the root vector; no scalar boundary candidate
or prescribed arithmetic basis vector is substituted for it. The concrete
kernel resolvent and arithmetic determinant identification are not constructed
in this file. Pencil singularity is an explicit analytic input. -/

namespace CompactDualResolvent

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- Singularity of identity minus a compact operator gives an actual nonzero
kernel vector, not merely a spectral label. -/
theorem pencil_has_kernel (R : E →L[ℂ] E) (hR : IsCompactOperator R)
    (a : ℂ) (hsing : ¬ IsUnit (1 - a • R)) :
    ∃ u : E, u ≠ 0 ∧ u = a • R u := by
  have hspec : (1 : ℂ) ∈ spectrum ℂ (a • R) := by
    simpa only [spectrum.mem_iff, map_one] using hsing
  have hc : IsCompactOperator (a • R) := hR.smul a
  obtain ⟨u, hu⟩ :=
    ((hc.hasEigenvalue_iff_mem_spectrum one_ne_zero).mpr hspec).exists_hasEigenvector
  refine ⟨u, hu.2, ?_⟩
  simpa only [ContinuousLinearMap.coe_smul', Pi.smul_apply, one_smul] using
    hu.apply_eq_smul.symm

/-- The resolvent takes values in the operator domain. Its right-inverse
identity turns a pencil root into a nonzero domain eigenvector `R u`.
`T` itself need not be bounded or defined on all of `E`. -/
theorem resolvent_root (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (R : E →L[ℂ] D) (lambda0 lambda : ℂ)
    (hR : IsCompactOperator (D.subtypeL.comp R))
    (hright : ∀ x, T (R x) - lambda0 • (R x : E) = x)
    (hsing : ¬ IsUnit (1 - (lambda - lambda0) • (D.subtypeL.comp R))) :
    ∃ v : D, (v : E) ≠ 0 ∧ T v = lambda • (v : E) := by
  obtain ⟨u, hu, heq⟩ := pencil_has_kernel _ hR (lambda - lambda0) hsing
  change u = (lambda - lambda0) • (R u : E) at heq
  refine ⟨R u, ?_, ?_⟩
  · intro hz
    apply hu
    simpa only [hz, smul_zero] using heq
  · have h := (hright u).trans heq
    rw [sub_smul] at h
    exact sub_left_inj.mp h

theorem parameter_diagonal_im (rho : ℂ) (g : ℝ) :
    (rho * (1 - rho) * (g : ℂ)).im = rho.im * (1 - 2 * rho.re) * g := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Calculate the positive norm and complex diagonal of that domain vector.
Neither the norm nor the diagonal is supplied as independent scalar data. -/
theorem resolvent_root_diagonal (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    (R : E →L[ℂ] D) (lambda0 rho : ℂ)
    (hR : IsCompactOperator (D.subtypeL.comp R))
    (hright : ∀ x, T (R x) - lambda0 • (R x : E) = x)
    (hsing : ¬ IsUnit (1 - (rho * (1 - rho) - lambda0) • (D.subtypeL.comp R))) :
    ∃ v : D, (v : E) ≠ 0 ∧ T v = (rho * (1 - rho)) • (v : E) ∧
      0 < ‖(v : E)‖ ^ 2 ∧
      ⟪(v : E), T v⟫_ℂ = rho * (1 - rho) * ((‖(v : E)‖ ^ 2 : ℝ) : ℂ) ∧
      (⟪(v : E), T v⟫_ℂ).im = rho.im * (1 - 2 * rho.re) * ‖(v : E)‖ ^ 2 := by
  obtain ⟨v, hv, heigen⟩ := resolvent_root D T R lambda0 (rho * (1 - rho))
    hR hright hsing
  have hd : ⟪(v : E), T v⟫_ℂ =
      rho * (1 - rho) * ((‖(v : E)‖ ^ 2 : ℝ) : ℂ) := by
    rw [heigen, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp
  refine ⟨v, hv, heigen, sq_pos_of_pos (norm_pos_iff.mpr hv), hd, ?_⟩
  rw [hd, parameter_diagonal_im]

omit [CompleteSpace E] in
/-- Only reality of the diagonal on this eigenvector is needed, not global
self-adjointness, a Gram isometry, or a transported orbit. -/
theorem real_root_diagonal_forces_line (D : Submodule ℂ E) (T : D →ₗ[ℂ] E)
    {rho : ℂ} {v : D} (hv : (v : E) ≠ 0) (hnonreal : rho.im ≠ 0)
    (heigen : T v = (rho * (1 - rho)) • (v : E))
    (hreal : (⟪(v : E), T v⟫_ℂ).im = 0) : rho.re = 1 / 2 := by
  have hd : (⟪(v : E), T v⟫_ℂ).im =
      rho.im * (1 - 2 * rho.re) * ‖(v : E)‖ ^ 2 := by
    have hself : ⟪(v : E), (v : E)⟫_ℂ = ((‖(v : E)‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [heigen, inner_smul_right, hself, parameter_diagonal_im]
  rw [hd] at hreal
  have hg : 0 < ‖(v : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hp := (mul_eq_zero.mp hreal).resolve_right (ne_of_gt hg)
  have hb := (mul_eq_zero.mp hp).resolve_left hnonreal
  linarith

/-- This is a scalar normalization, not an identification of the geometric
Casimir operator with `-4 T`. The latter is unnecessary for the pencil route. -/
theorem casimir_parameter (rho : ℂ) :
    -4 * (rho * (1 - rho)) = 4 * rho * (rho - 1) := by ring

#print axioms pencil_has_kernel
#print axioms resolvent_root
#print axioms resolvent_root_diagonal
#print axioms real_root_diagonal_forces_line

end CompactDualResolvent
