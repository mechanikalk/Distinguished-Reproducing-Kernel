-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
Exact return of the scalar Gram kernel by one continuous complex-linear
transport preserves the full K-generated Hilbert norm. This uses the density
of kernel sections, not an independently supplied isometry or measure.

Identification of this transport with the whole-state action's response is
still required. The theorem neither constructs that response nor establishes
its channel factorization.
-/

noncomputable section
namespace Drk.DRK.KernelTransport

open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

-- Review role: MAIN | KernelTransport.ReturnsKernel
def ReturnsKernel (T : H →L[ℂ] H) : Prop :=
  ∀ z w : X, ⟪T (RKHS.kerFun H z 1), T (RKHS.kerFun H w 1)⟫_ℂ =
    RKHS.kernel H z w 1

/-- Section comparisons determine the entire continuous operator T* T. -/
-- Review role: MAIN | KernelTransport.adjoint_comp_eq_id
theorem adjoint_comp_eq_id (T : H →L[ℂ] H) (hK : ReturnsKernel T) :
    T.adjoint.comp T = ContinuousLinearMap.id ℂ H := by
  apply ContinuousLinearMap.ext_on
    (s := {RKHS.kerFun H z v | (z : X) (v : ℂ)})
  · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, RKHS.kerFun_dense,
      Submodule.top_coe]
  · rintro _ ⟨w, v, rfl⟩
    have hunit : T.adjoint (T (RKHS.kerFun H w 1)) = RKHS.kerFun H w 1 := by
      apply RKHS.ext
      intro z
      have h := hK z w
      rw [← T.adjoint_inner_right, RKHS.kerFun_inner] at h
      rw [RKHS.kerFun_apply]
      simpa using h
    have hscale : RKHS.kerFun H w v = v • RKHS.kerFun H w 1 := by
      simpa using (RKHS.kerFun H w).map_smul v (1 : ℂ)
    simp [hscale, hunit]

/-- Exact Gram-kernel return preserves the entire inner product, not just samples. -/
-- Review role: SUPPORT | KernelTransport.inner_preserved
theorem inner_preserved (T : H →L[ℂ] H) (hK : ReturnsKernel T) (v w : H) :
    ⟪T v, T w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have hw := congrArg (fun S : H →L[ℂ] H => S w) (adjoint_comp_eq_id T hK)
  change T.adjoint (T w) = w at hw
  rw [← T.adjoint_inner_right, hw]

-- Review role: SUPPORT | KernelTransport.norm_preserved
theorem norm_preserved (T : H →L[ℂ] H) (hK : ReturnsKernel T) (v : H) :
    ‖T v‖ = ‖v‖ :=
  (T.toLinearMap.isometryOfInner (inner_preserved T hK)).norm_map v

end Drk.DRK.KernelTransport
