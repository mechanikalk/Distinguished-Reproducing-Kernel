import Drk.Papers.DistinguishedReproducingKernel.KernelSectionExtension
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-!
Exploration: a projection remainder and its transport by the existing DRK API.
No zeta estimate, arithmetic realization, or new DRK premise is asserted.
This file is deliberately outside the active Drk import closure.
-/

noncomputable section
namespace Drk.Exploration.KernelRemainder

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def gap (P : H →L[ℂ] H) (x : H) : ℝ := ‖x‖ ^ 2 - ‖P x‖ ^ 2

/-- The loss in squared norm is precisely the squared orthogonal remainder. -/
theorem projection_gap (S : Submodule ℂ H) [S.HasOrthogonalProjection] (x : H) :
    gap S.starProjection x = ‖Sᗮ.starProjection x‖ ^ 2 := by
  have h := S.norm_sq_eq_add_norm_sq_starProjection x
  dsimp [gap]
  linarith

theorem projection_gap_nonneg (S : Submodule ℂ H) [S.HasOrthogonalProjection] (x : H) :
    0 ≤ gap S.starProjection x := by
  rw [projection_gap]
  positivity

theorem projection_gap_zero_iff (S : Submodule ℂ H) [S.HasOrthogonalProjection] (x : H) :
    gap S.starProjection x = 0 ↔ x ∈ S := by
  rw [gap, sub_eq_zero]
  constructor
  · intro h
    apply (S.mem_iff_norm_starProjection x).mpr
    nlinarith [norm_nonneg x, norm_nonneg (S.starProjection x)]
  · intro h
    rw [(S.mem_iff_norm_starProjection x).mp h]

/-- Moving both the vector and its readout preserves the same gap. -/
theorem gap_isometry (U : H →ₗᵢ[ℂ] H) (P P' : H →L[ℂ] H)
    (hP : ∀ x, P' (U x) = U (P x)) (x : H) :
    gap P' (U x) = gap P x := by
  simp only [gap, hP, U.norm_map]

variable [CompleteSpace H] {X : Type*} [RKHS ℂ H X ℂ]

/-- Exact DRK kernel transport cannot manufacture a positive gap. -/
theorem gap_of_kernel_return (T : H →L[ℂ] H)
    (hT : DRK.KernelTransport.ReturnsKernel T) (P P' : H →L[ℂ] H)
    (hP : ∀ x, P' (T x) = T (P x)) (x : H) :
    gap P' (T x) = gap P x := by
  simp only [gap, hP, DRK.KernelTransport.norm_preserved T hT]

/-- The square here is a complex square, not an absolute square.
Its reality/nonnegativity is not asserted without the tensor/symmetry bridge. -/
def secondMoment {ι : Type*} [Fintype ι] (f : ι → H) (m : ι → ℝ) : ℂ :=
  ∑ i, ∑ j, (m i * m j : ℝ) * (inner ℂ (f i) (f j)) ^ 2

theorem secondMoment_of_kernel_return {ι : Type*} [Fintype ι]
    (T : H →L[ℂ] H) (hT : DRK.KernelTransport.ReturnsKernel T)
    (f : ι → H) (m : ι → ℝ) :
    secondMoment (fun i => T (f i)) m = secondMoment f m := by
  simp only [secondMoment, DRK.KernelTransport.inner_preserved T hT]

/-- The constructed operator, rather than a separately postulated isometry. -/
theorem secondMoment_of_section_extension {ι : Type*} [Fintype ι]
    (ψ : X → H) (hψ : DRK.KernelSectionExtension.GramPreserving ψ)
    (f : ι → H) (m : ι → ℝ) :
    secondMoment (fun i => DRK.KernelSectionExtension.operator ψ (f i)) m =
      secondMoment f m :=
  secondMoment_of_kernel_return _ (DRK.KernelSectionExtension.returnsKernel ψ hψ) f m

/-- A pointwise conditional arithmetic transfer, with every estimate explicit. -/
theorem proportion_gain {n N S D C a b err : ℝ}
    (hN : 0 < N) (ha : a < 1)
    (hcount : 2 * N - S + D ≤ n)
    (hsecond : S ≤ C * N)
    (hdefect : a * n - b * N - err ≤ D) :
    (2 - C - b - err / N) / (1 - a) ≤ n / N := by
  have hmain : (2 - C - b) * N - err ≤ (1 - a) * n := by nlinarith
  apply (div_le_iff₀ (sub_pos.mpr ha)).mpr
  apply (le_of_mul_le_mul_right (a := N) ?_ hN)
  field_simp
  nlinarith [hmain]

#print axioms projection_gap
#print axioms projection_gap_zero_iff
#print axioms gap_of_kernel_return
#print axioms secondMoment_of_section_extension
#print axioms proportion_gain

end Drk.Exploration.KernelRemainder
