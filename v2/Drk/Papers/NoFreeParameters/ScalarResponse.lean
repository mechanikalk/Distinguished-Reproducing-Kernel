-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
A conditional route to the C5 real line and part of C6.

Inputs: a real Hilbert response space and a nonzero continuous scalar defect.
Their origin in the SAME DRK construction remains an obligation, including
boundary localization and the interpretation as a first variation. Riesz
representation then constructs the line; it is not an input rank assumption.
No C7, complex-line identification, or dimension-selection premise is used.
-/

noncomputable section
namespace Drk.FPL.ScalarResponse

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]

-- Review role: ALTERNATIVE | ScalarResponse.normal
def normal (r : V →L[ℝ] ℝ) : V := (InnerProductSpace.toDual ℝ V).symm r

-- Review role: ALTERNATIVE | ScalarResponse.absorber
def absorber (r : V →L[ℝ] ℝ) : Submodule ℝ V :=
  Submodule.span ℝ {normal r}

-- Review role: ALTERNATIVE | ScalarResponse.normal_represents
theorem normal_represents (r : V →L[ℝ] ℝ) (v : V) :
    ⟪normal r, v⟫_ℝ = r v := InnerProductSpace.toDual_symm_apply

-- Review role: ALTERNATIVE | ScalarResponse.normal_ne_zero
theorem normal_ne_zero (r : V →L[ℝ] ℝ) (hr : r ≠ 0) : normal r ≠ 0 := by
  intro h
  apply hr
  ext v
  have hv := normal_represents r v
  simpa [h] using hv.symm

-- Review role: ALTERNATIVE | ScalarResponse.absorber_rank_one
theorem absorber_rank_one (r : V →L[ℝ] ℝ) (hr : r ≠ 0) :
    Module.finrank ℝ (absorber r) = 1 :=
  finrank_span_singleton (normal_ne_zero r hr)

/-- Directions invisible to this scalar defect are perpendicular to its generated line. -/
-- Review role: ALTERNATIVE | ScalarResponse.kernel_eq_absorber_orthogonal
theorem kernel_eq_absorber_orthogonal (r : V →L[ℝ] ℝ) :
    r.ker = (absorber r)ᗮ := by
  ext v
  rw [LinearMap.mem_ker, absorber, Submodule.mem_orthogonal_singleton_iff_inner_right,
    normal_represents]
  rfl

-- Review role: ALTERNATIVE | ScalarResponse.absorber_eq_kernel_orthogonal
theorem absorber_eq_kernel_orthogonal (r : V →L[ℝ] ℝ) :
    absorber r = r.kerᗮ := by
  letI : FiniteDimensional ℝ (absorber r) := by
    change FiniteDimensional ℝ (Submodule.span ℝ {normal r})
    infer_instance
  rw [kernel_eq_absorber_orthogonal]
  exact (Submodule.orthogonal_orthogonal (absorber r)).symm

/-- The unique correction in the generated line with prescribed scalar response. -/
-- Review role: ALTERNATIVE | ScalarResponse.correction
def correction (r : V →L[ℝ] ℝ) (a : ℝ) : V :=
  (a / ⟪normal r, normal r⟫_ℝ) • normal r

-- Review role: ALTERNATIVE | ScalarResponse.correction_mem
theorem correction_mem (r : V →L[ℝ] ℝ) (a : ℝ) :
    correction r a ∈ absorber r :=
  Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

-- Review role: ALTERNATIVE | ScalarResponse.correction_response
theorem correction_response (r : V →L[ℝ] ℝ) (hr : r ≠ 0) (a : ℝ) :
    r (correction r a) = a := by
  have hn : ⟪normal r, normal r⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr (normal_ne_zero r hr)
  simp only [correction, map_smul, smul_eq_mul, ← normal_represents]
  exact div_mul_cancel₀ a hn

-- Review role: ALTERNATIVE | ScalarResponse.response_injective_on_absorber
theorem response_injective_on_absorber (r : V →L[ℝ] ℝ) (hr : r ≠ 0)
    {v w : V} (hv : v ∈ absorber r) (hw : w ∈ absorber r) (h : r v = r w) : v = w := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hn : r (normal r) ≠ 0 := by
    rw [← normal_represents]
    exact inner_self_ne_zero.mpr (normal_ne_zero r hr)
  simp only [map_smul, smul_eq_mul] at h
  exact congrArg (fun c : ℝ => c • normal r) (mul_right_cancel₀ hn h)

-- Review role: ALTERNATIVE | ScalarResponse.unique_correction
theorem unique_correction (r : V →L[ℝ] ℝ) (hr : r ≠ 0) (a : ℝ) :
    ∃! v : V, v ∈ absorber r ∧ r v = a := by
  refine ⟨correction r a, ⟨correction_mem r a, correction_response r hr a⟩, ?_⟩
  intro v hv
  exact response_injective_on_absorber r hr hv.1 (correction_mem r a)
    (hv.2.trans (correction_response r hr a).symm)

/-- Scalar exactness removes the defect but can leave directions in its kernel. -/
-- Review role: ALTERNATIVE | ScalarResponse.remainder_in_kernel
theorem remainder_in_kernel (r : V →L[ℝ] ℝ) (hr : r ≠ 0) (v : V) :
    v - correction r (r v) ∈ r.ker := by
  change r (v - correction r (r v)) = 0
  rw [map_sub, correction_response r hr, sub_self]

/-- In the optional scalar-defect construction, preserving the norm of the
ENTIRE admitted response through its canonical correction forces exhaustion.
Preserving only the scalar readout is insufficient. The identification of this
correction with the full DRK response is still an explicit construction obligation. -/
-- Review role: ALTERNATIVE | ScalarResponse.exhaustion_of_metric_preserving_correction
theorem exhaustion_of_metric_preserving_correction (r : V →L[ℝ] ℝ) (hr : r ≠ 0)
    (A : Submodule ℝ V) (hline : absorber r ≤ A)
    (hmetric : ∀ v ∈ A, ‖correction r (r v)‖ = ‖v‖) : A = absorber r := by
  apply le_antisymm
  · intro v hv
    have hrem : v - correction r (r v) ∈ A :=
      A.sub_mem hv (hline (correction_mem r (r v)))
    have hm := hmetric (v - correction r (r v)) hrem
    rw [map_sub, correction_response r hr, sub_self] at hm
    simp only [correction, zero_div, zero_smul, norm_zero] at hm
    have heq : v = correction r (r v) := sub_eq_zero.mp (norm_eq_zero.mp hm.symm)
    rw [heq]
    exact correction_mem r (r v)
  · exact hline

/-- Isometries preserving the scalar defect fix its generated normal. -/
-- Review role: ALTERNATIVE | ScalarResponse.normal_fixed
theorem normal_fixed (r : V →L[ℝ] ℝ) (g : V ≃ₗᵢ[ℝ] V)
    (hg : ∀ v, r (g v) = r v) : g (normal r) = normal r := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w, rfl⟩ := g.surjective v
  rw [g.inner_map_map, normal_represents, normal_represents, hg]

-- Review role: ALTERNATIVE | ScalarResponse.absorber_preserved
theorem absorber_preserved (r : V →L[ℝ] ℝ) (g : V ≃ₗᵢ[ℝ] V)
    (hg : ∀ v, r (g v) = r v) {v : V} (hv : v ∈ absorber r) :
    g v ∈ absorber r := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, normal_fixed r g hg]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

end Drk.FPL.ScalarResponse
