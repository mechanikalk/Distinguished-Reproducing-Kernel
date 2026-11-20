import Drk.Papers.NoFreeParameters.RealEvaluationNormalizer
import Drk.Papers.NoFreeParameters.CompactCubicSemilinearTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.RealEvaluationNormalizer

private def scalarFamily (z : ℂ) : ℂ →ₗ[ℂ] ℂ := z • LinearMap.id

private theorem scalarFamily_commutant (T : ℂ →ₗ[ℝ] ℂ)
    (h : ∀ z v, T (scalarFamily z v) = scalarFamily z (T v)) :
    ∃ c : ℂ, ∀ v, T v = c • v := by
  refine ⟨T 1, ?_⟩
  intro v
  simpa [scalarFamily, mul_comm] using h v 1

-- The orientation choice is uniform on a full complex carrier, including
-- when its real transport was never bundled as a complex-linear map.
example :
    (∀ c v : ℂ, (LinearEquiv.refl ℝ ℂ) (c • v) =
      c • (LinearEquiv.refl ℝ ℂ) v) ∨
    (∀ c v : ℂ, (LinearEquiv.refl ℝ ℂ) (c • v) =
      star c • (LinearEquiv.refl ℝ ℂ) v) := by
  apply complex_or_conjugate scalarFamily scalarFamily_commutant
    (LinearEquiv.refl ℝ ℂ) id Function.surjective_id (fun _ => 1)
  · intro z; norm_num
  · intro z v; simp

-- Conjugation normalizes the same family by the onto conjugate label map.
-- Therefore an argument that silently chooses only the positive orientation
-- would discard a genuine normalizer.
example :
    (∀ c v : ℂ, Complex.conjAe (c • v) = c • Complex.conjAe v) ∨
      (∀ c v : ℂ, Complex.conjAe (c • v) = star c • Complex.conjAe v) := by
  apply complex_or_conjugate scalarFamily scalarFamily_commutant
    Complex.conjAe.toLinearEquiv Complex.conjAe Complex.conjAe.surjective
    (fun _ => 1)
  · intro z; norm_num
  · intro z v; simp [scalarFamily]

example (v : ℂ) : conjugateI Complex.conjAe.toLinearEquiv v = -Complex.I • v := by
  change star (Complex.I * star v) = -Complex.I * v
  simp

-- The negative branch is not also complex linear: it reverses the actual i.
example : ¬ (∀ c v : ℂ, Complex.conjAe (c • v) = c • Complex.conjAe v) := by
  intro h
  have hi := h Complex.I 1
  have h := congrArg Complex.im hi
  norm_num at h

-- The square is preserved before the scalar-commutant classification and
-- does not require any topology or phase-flow differentiation.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (U : V ≃ₗ[ℝ] V) (v : V) :
    conjugateI U (conjugateI U v) = -v := conjugateI_square U v

open Drk.FPL.CompactCubicSections Drk.FPL.CompactCubicEvaluationCommutant
open Drk.FPL.CompactCubicKernelLift Drk.FPL.CompactCubicSemilinearTransport

-- Exact kernel preservation supplies local energy naturality for the actual
-- finite carrier. No local covariance premise is added to this check.
example (z : Vec) (f : sectionSpace) :
    lift quarterLabels quarterLabels_preservesKernel (energy z f) =
      energy (quarterLabels z) (lift quarterLabels quarterLabels_preservesKernel f) :=
  actual_kernel_lift_energy quarterLabels quarterLabels_preservesKernel z f

-- The actual conjugating symmetry also normalizes the same local operators.
-- Its scalar values conjugate rather than silently staying fixed.
example (z : Vec) (f : sectionSpace) :
    conjugation (energy z f) = energy (fun i => star (z i)) (conjugation f) := by
  change conjugation ((f : Vec → ℂ) z • kernelVector z) =
    (conjugation f : Vec → ℂ) (fun i => star (z i)) •
      kernelVector (fun i => star (z i))
  rw [conjugation_complex_smul, conjugation_evaluation]
  congr 1
  apply Subtype.ext
  exact conjugation_kernel_section z _

-- The complete compact-cubic specialization assumes no commutant certificate:
-- it uses the one calculated from the actual maintained kernel.
example (U : sectionSpace ≃ₗ[ℝ] sectionSpace) (e : Vec ≃ Vec)
    (h : ∀ z f, U (energy z f) = energy (e z) (U f)) :
    (∀ c : ℂ, ∀ f, U (c • f) = c • U f) ∨
      (∀ c : ℂ, ∀ f, U (c • f) = star c • U f) := by
  apply actual_complex_or_conjugate U e e.surjective (fun _ => 1)
  · intro z; norm_num
  · simpa only [one_smul] using h

#print axioms conjugateI_commutes
#print axioms conjugateI_square
#print axioms conjugateI_eq_or_neg
#print axioms complex_or_conjugate
#print axioms actual_kernel_lift_energy
#print axioms actual_complex_or_conjugate
