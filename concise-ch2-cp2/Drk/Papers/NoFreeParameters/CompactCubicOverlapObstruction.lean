import Drk.Papers.NoFreeParameters.CompactKernelChartTransition
import Drk.Papers.NoFreeParameters.CubicTransitionNoExtension
import Drk.Papers.NoFreeParameters.OctonionicCircleContraction
import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
The compact chart obstruction requires only ONE actual kernel section.
The origin section is the affine constant 1, whose homogeneous representative
is Z0^3 and whose other chart coefficient is y^3. A hypothetical continuous
invertible real two-dimensional overlap transition must transport those two
coefficients. Its inverse applied to 1 would therefore extend the nonzero
circle weight -3 across the quaternionic unit sphere, which is impossible.

The transition is real-linear, with no multiplicativity in its chart label
and no complex-linearity assumed. This rules out a specific compact-base
bundle extension. It does not derive that extension from the full datum or
exclude larger fibers, frame-space bundles, or every H/O realization.
-/

noncomputable section
namespace Drk.FPL.CompactCubicOverlapObstruction

open CompactKernelChartTransition CompactCubicSections KernelJetCarrier
open QuaternionicPhaseCharacter QuaternionicPhaseEmbedding ActualPhaseCharacter

private theorem homogeneous_origin (Z : Fin 3 → ℂ) :
    homogeneousCubic (Pi.single 0 1) Z = Z 0 ^ 3 := by
  classical
  unfold homogeneousCubic
  rw [Finset.sum_eq_single 0]
  · simp [firstDegree, secondDegree]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- The one coefficient used below belongs to the actual origin kernel
section, not an independently prescribed cubic representation. -/
-- Review role: MAIN | CompactCubicOverlapObstruction.origin_section_identification
theorem origin_section_identification :
    (coordinateEquiv (Pi.single 0 1) : (Fin 2 → ℂ) → ℂ) =
      kernelSection true 3 (0 : Fin 2 → ℂ) := by
  funext z
  change synthesis (Pi.single 0 1) z = _
  rw [← homogeneousCubic_affine]
  rw [homogeneous_origin]
  simp [kernelSection, kernel, overlap]

/-- The exact same section has coefficients 1 and y^3 in the two actual
compact charts. A single section already detects the cubic transition. -/
-- Review role: MAIN | CompactCubicOverlapObstruction.origin_section_charts
theorem origin_section_charts (x y : ℂ) :
    homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![1, x, 0] = 1 ∧
    homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![y, 1, 0] = y ^ 3 := by
  simp only [homogeneousSection, LinearEquiv.symm_apply_apply, homogeneous_origin]
  simp

private theorem inverse_column_nonzero (T : (ℂ →L[ℝ] ℂ)ˣ) :
    ((↑T⁻¹ : ℂ →L[ℝ] ℂ) 1) ≠ 0 := by
  intro hz
  have h' := congrArg (fun z : ℂ => (↑T : ℂ →L[ℝ] ℂ) z) hz
  have hone : (↑T : ℂ →L[ℝ] ℂ) ((↑T⁻¹ : ℂ →L[ℝ] ℂ) 1) = 1 := by
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) T.mul_inv
  simp [hone] at h'

/-- No continuous invertible REAL two-dimensional transition on the unit
quaternions can transport even this one actual section's chart coefficients.
No group-representation, unitary, or scalar-multiplier law is required. -/
-- Review role: MAIN | CompactCubicOverlapObstruction.no_real_transition_for_origin_section
theorem no_real_transition_for_origin_section
    (τ : PhaseGroup → (ℂ →L[ℝ] ℂ)ˣ) (hτ : Continuous τ)
    (hsection : ∀ ζ : unitary ℂ,
      (↑(τ (circleEmbedding ζ)) : ℂ →L[ℝ] ℂ)
        (homogeneousSection (coordinateEquiv (Pi.single 0 1))
          ![(ζ : ℂ)⁻¹, 1, 0]) =
      homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![1, (ζ : ℂ), 0]) :
    False := by
  let g : PhaseGroup → ℂ := fun q => (↑(τ q)⁻¹ : ℂ →L[ℝ] ℂ) 1
  have hg : Continuous g :=
    (Units.continuous_coe_inv.comp hτ).clm_apply continuous_const
  have hcircle (ζ : unitary ℂ) : g (circleEmbedding ζ) = ((ζ : ℂ)⁻¹) ^ 3 := by
    have h := hsection ζ
    rw [(origin_section_charts (ζ : ℂ) ((ζ : ℂ)⁻¹)).1,
      (origin_section_charts (ζ : ℂ) ((ζ : ℂ)⁻¹)).2] at h
    have hid := congrArg (fun A : ℂ →L[ℝ] ℂ => A (((ζ : ℂ)⁻¹) ^ 3))
      (τ (circleEmbedding ζ)).inv_mul
    calc
      g (circleEmbedding ζ) =
          (↑(τ (circleEmbedding ζ))⁻¹ : ℂ →L[ℝ] ℂ)
            ((↑(τ (circleEmbedding ζ)) : ℂ →L[ℝ] ℂ) (((ζ : ℂ)⁻¹) ^ 3)) := by
        dsimp [g]
        rw [h]
      _ = _ := hid
  apply CubicTransitionNoExtension.no_nonzero_circle_weight (-3) (by norm_num)
    g hg (fun q => inverse_column_nonzero (τ q))
  intro t
  rw [hcircle]
  dsimp only [realPhase]
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The same one-section obstruction holds on the punctured octonion
overlap by restricting its real transition to the calculated quaternion
slice. This uses no group structure on unit octonions. -/
-- Review role: MAIN | CompactCubicOverlapObstruction.no_octonionic_real_transition_for_origin_section
theorem no_octonionic_real_transition_for_origin_section
    (τ : OctonionicCircleContraction.Punctured → (ℂ →L[ℝ] ℂ)ˣ)
    (hτ : Continuous τ)
    (hsection : ∀ ζ : unitary ℂ,
      (↑(τ (OctonionicCircleContraction.embedding (circleEmbedding ζ))) : ℂ →L[ℝ] ℂ)
        (homogeneousSection (coordinateEquiv (Pi.single 0 1))
          ![(ζ : ℂ)⁻¹, 1, 0]) =
      homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![1, (ζ : ℂ), 0]) :
    False :=
  no_real_transition_for_origin_section
    (fun q => τ (OctonionicCircleContraction.embedding q))
    (hτ.comp OctonionicCircleContraction.embedding_continuous) hsection

end Drk.FPL.CompactCubicOverlapObstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
