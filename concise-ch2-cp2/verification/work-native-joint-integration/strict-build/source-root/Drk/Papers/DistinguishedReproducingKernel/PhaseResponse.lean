-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Phase response obtained directly from a nonzero section of a complex positive
kernel, without a separately supplied scalar defect. Complex positivity is the
candidate representation of DRK §6, not a consequence proved from C1–C4.

The real line below is a section-fiber phase tangent. Identifying it with the
whole-state action's boundary response remains a construction obligation.
-/

noncomputable section
namespace Drk.DRK.PhaseResponse

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H

local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

-- Review role: SUPPORT | PhaseResponse.orbit
def orbit (k : H) (t : ℝ) : H := Complex.exp ((t : ℂ) * Complex.I) • k

-- Review role: SUPPORT | PhaseResponse.phaseLine
def phaseLine (k : H) : Submodule ℝ H := Submodule.span ℝ {Complex.I • k}

-- Review role: SUPPORT | PhaseResponse.tangent_ne_zero
theorem tangent_ne_zero {k : H} (hk : k ≠ 0) : Complex.I • k ≠ 0 :=
  smul_ne_zero Complex.I_ne_zero hk

-- Review role: SUPPORT | PhaseResponse.phaseLine_rank_one
theorem phaseLine_rank_one {k : H} (hk : k ≠ 0) :
    Module.finrank ℝ (phaseLine k) = 1 :=
  finrank_span_singleton (tangent_ne_zero hk)

-- Review role: SUPPORT | PhaseResponse.orbit_hasDerivAt_zero
theorem orbit_hasDerivAt_zero (k : H) :
    HasDerivAt (orbit k) (Complex.I • k) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  simpa [orbit] using ((h.mul_const Complex.I).cexp.smul_const k)

/-- The line is transported by every complex linear isometry; no basis is chosen. -/
-- Review role: SUPPORT | PhaseResponse.phaseLine_equivariant
theorem phaseLine_equivariant (U : H ≃ₗᵢ[ℂ] H) {k v : H}
    (hv : v ∈ phaseLine k) : U v ∈ phaseLine (U k) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hreal : U (a • (Complex.I • k)) = a • U (Complex.I • k) :=
    (U.restrictScalars ℝ).map_smul a (Complex.I • k)
  rw [hreal, U.map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- Common unit phase preserves the Gram kernel, despite nonzero section motion. -/
-- Review role: SUPPORT | PhaseResponse.common_phase_preserves_pairing
theorem common_phase_preserves_pairing (c : ℂ) (hc : star c * c = 1) (v w : H) :
    ⟪c • v, c • w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc]
  change star c * c * ⟪v, w⟫_ℂ = _
  rw [hc, one_mul]

section Kernel

variable {X : Type*} [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Nonzero scalar kernel supplies a nonzero evaluation section. -/
-- Review role: SUPPORT | PhaseResponse.exists_nonzero_section
theorem exists_nonzero_section (hK : ∃ z w : X, RKHS.kernel H z w 1 ≠ 0) :
    ∃ w : X, RKHS.kerFun H w 1 ≠ 0 := by
  obtain ⟨z, w, hzw⟩ := hK
  refine ⟨w, fun hw => hzw ?_⟩
  rw [← RKHS.kerFun_apply, hw]
  simp

/-- C1's nonzero K has an actual nonzero phase derivative in this representation. -/
-- Review role: BRIDGE | PhaseResponse.kernel_supplies_phase
theorem kernel_supplies_phase (hK : ∃ z w : X, RKHS.kernel H z w 1 ≠ 0) :
    ∃ w : X, RKHS.kerFun H w 1 ≠ 0 ∧
      HasDerivAt (orbit (RKHS.kerFun H w 1))
        (Complex.I • RKHS.kerFun H w 1) 0 ∧
      Complex.I • RKHS.kerFun H w 1 ≠ 0 ∧
      Module.finrank ℝ (phaseLine (RKHS.kerFun H w 1)) = 1 := by
  obtain ⟨w, hw⟩ := exists_nonzero_section hK
  exact ⟨w, hw, orbit_hasDerivAt_zero _, tangent_ne_zero hw, phaseLine_rank_one hw⟩

end Kernel

/-- Specialization to H_K constructed from K, reusing the existing RKHS foundation. -/
-- Review role: BRIDGE | PhaseResponse.generated_kernel_supplies_phase
theorem generated_kernel_supplies_phase {X : Type*}
    (K : Matrix X X (ℂ →L[ℂ] ℂ)) [Fact K.PosSemidef]
    (hK : ∃ z w : X, K z w 1 ≠ 0) :
    ∃ w : X, RKHS.kerFun (RKHS.OfKernel K) w 1 ≠ 0 ∧
      HasDerivAt (orbit (RKHS.kerFun (RKHS.OfKernel K) w 1))
        (Complex.I • RKHS.kerFun (RKHS.OfKernel K) w 1) 0 ∧
      Complex.I • RKHS.kerFun (RKHS.OfKernel K) w 1 ≠ 0 ∧
      Module.finrank ℝ (phaseLine (RKHS.kerFun (RKHS.OfKernel K) w 1)) = 1 := by
  apply kernel_supplies_phase
  simpa only [RKHS.OfKernel.kernel_ofKernel] using hK

end Drk.DRK.PhaseResponse
