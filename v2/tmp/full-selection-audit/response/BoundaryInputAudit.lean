import Drk.Papers.NoFreeParameters.KernelGeometryBridge
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace Drk.FPL.ResponseInputAudit

open Drk.DRK KernelBoundaryResponse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A redundant input: when the actual two-term coefficient is nonzero,
preservation by that return already gives preservation by its generator. -/
theorem generator_preserves_of_return_preserves
    (A : Submodule ℂ H) (Q : H →L[ℂ] H) (a b : ℝ) (hb : b ≠ 0)
    (hstable : ∀ x ∈ A, ReturnInvariant.twoTerm Q a b x ∈ A) :
    ∀ x ∈ A, Q x ∈ A := by
  intro x hx
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hv := A.smul_mem (b : ℂ)⁻¹
    (A.sub_mem (hstable x hx) (A.smul_mem (a : ℂ) hx))
  change (b : ℂ)⁻¹ • ((a : ℂ) • x + (b : ℂ) • Q x - (a : ℂ) • x) ∈ A at hv
  simpa only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hbC, one_smul] using hv

/-- For the already-preserved absorber, the C7 proof's channel condition
is equivalent to C7 under exact skew return. Contradiction changes neither
the statement nor the remaining supplier obligation. -/
theorem channel_iff_c7 [CompleteSpace H] {X : Type*} [RKHS ℂ H X ℂ]
    (R : Exhaustion.ResponseData H) (Q : H →L[ℂ] H)
    (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hK : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b))
    (habsorber : ∀ x ∈ R.absorber, Q x ∈ R.absorber) :
    (∀ x ∈ R.admitted, ReturnInvariant.twoTerm Q a b x ∈ R.absorber) ↔ R.C7 := by
  constructor
  · exact JointResponse.exhaustion_of_twoTerm_kernel_return R Q hQ a b hK
  · intro h x hx
    change R.admitted = R.absorber at h
    rw [h] at hx
    exact JointResponse.twoTerm_preserves R.absorber Q habsorber a b x hx

/-- The canonical horizontal count can be computed, not supplied. This is
the existing v2-claude ChartDimension argument on the current v2 kernel. -/
theorem horizontal_eq_orthogonal (z : H) : horizontal z = (ℂ ∙ z)ᗮ := by
  ext v
  rw [mem_horizontal, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem horizontal_center_finrank {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) :
    Module.finrank ℂ (horizontal (center m ρ)) = m := by
  have hz : center m ρ ≠ 0 := by
    intro h
    have hh := congrArg (fun v : Chart m => v 0) h
    simp [center, hρ] at hh
  haveI : Fact (Module.finrank ℂ (Chart m) = m + 1) := by
    constructor
    simp [Chart]
  rw [horizontal_eq_orthogonal]
  exact Submodule.finrank_orthogonal_span_singleton hz

theorem dimension_two_of_canonical_c7 {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {u : Chart m} (hu : u ≠ 0)
    (hc7 : horizontal (center m ρ) = Submodule.span ℂ {u}) : m + 1 = 2 := by
  have hd := horizontal_center_finrank (m := m) hρ
  rw [hc7, finrank_span_singleton hu] at hd
  omega

#print axioms generator_preserves_of_return_preserves
#print axioms channel_iff_c7
#print axioms horizontal_center_finrank
#print axioms dimension_two_of_canonical_c7
end Drk.FPL.ResponseInputAudit
