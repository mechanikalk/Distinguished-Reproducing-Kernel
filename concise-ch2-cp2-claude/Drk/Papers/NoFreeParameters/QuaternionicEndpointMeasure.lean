import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
The actual radial norm density at the cubic endpoint of the quaternionic
Fueter section model. In quaternionic dimension one, the displayed coefficient
measure in Gimperlein--Goffeng, arXiv:2512.10018v2, section 7.2, is
`(1 - |q|^2)^(l-2) dq`. The radial coordinate `x = 1 - r^2` has density,
up to a positive constant, `(1-x) x^(l-2)` on `(0,1)`.

This module proves the one-dimensional integrability obstruction at `l=1`
directly. The polar-coordinate identification with the four-dimensional
measure, membership of a constant coefficient section, and identification
of a hypothetical DRK candidate with this section model are NOT inferred.
No boundary-supported measure or other value representation is excluded.
-/

noncomputable section
namespace Drk.FPL.QuaternionicEndpointMeasure

open MeasureTheory Set

-- Review role: SUPPORT | QuaternionicEndpointMeasure.radialDensity
def radialDensity (l : ℕ) (x : ℝ) : ℝ := (1 - x) * x ^ ((l : ℝ) - 2)

/-- The cubic diagonal requires degree one in the actual multiplier model;
its radial norm has a simple pole, not a finite beta moment. -/
-- Review role: MAIN | QuaternionicEndpointMeasure.degree_one_density
theorem degree_one_density (x : ℝ) : radialDensity 1 x = (1 - x) * x⁻¹ := by
  norm_num [radialDensity, Real.rpow_neg_one]

-- Review role: MAIN | QuaternionicEndpointMeasure.degree_one_not_integrable
theorem degree_one_not_integrable :
    ¬ IntegrableOn (radialDensity 1) (Ioo (0 : ℝ) 1) := by
  intro h
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
    integrable_const 1
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo (0 : ℝ) 1) := by
    apply (h.add hconst).congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Pi.add_apply, degree_one_density]
    field_simp [ne_of_gt hx.1]
    ring
  have hpow : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) := by
    simpa only [Real.rpow_neg_one] using hinv
  have hfalse := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (s := (-1 : ℝ)) (by norm_num : (0 : ℝ) < 1)).mp hpow
  exact (lt_irrefl (-1 : ℝ)) hfalse

/-- A nonzero constant coefficient norm or a positive global normalization
cannot repair this endpoint divergence. -/
-- Review role: MAIN | QuaternionicEndpointMeasure.degree_one_scaled_not_integrable
theorem degree_one_scaled_not_integrable (c : ℝ) (hc : c ≠ 0) :
    ¬ IntegrableOn (fun x => c * radialDensity 1 x) (Ioo (0 : ℝ) 1) := by
  intro h
  apply degree_one_not_integrable
  have h' := h.const_mul c⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h'

/-- The next degree is a regular integrable density, so the endpoint failure
is not an artifact of rejecting every member of the model. -/
-- Review role: DIAGNOSTIC | QuaternionicEndpointMeasure.degree_two_integrable
theorem degree_two_integrable :
    IntegrableOn (radialDensity 2) (Ioo (0 : ℝ) 1) := by
  have h : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  have hi : IntegrableOn (fun x : ℝ => 1 - x) (Icc (0 : ℝ) 1) :=
    h.integrableOn_Icc
  have heq : radialDensity 2 = fun x : ℝ => 1 - x := by
    funext x
    norm_num [radialDensity]
  rw [heq]
  exact hi.mono_set Ioo_subset_Icc_self

end Drk.FPL.QuaternionicEndpointMeasure
