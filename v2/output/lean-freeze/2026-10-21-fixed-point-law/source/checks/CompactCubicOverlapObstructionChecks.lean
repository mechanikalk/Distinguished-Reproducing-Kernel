import Drk.Papers.NoFreeParameters.CompactCubicOverlapObstruction

noncomputable section
open Drk.FPL CompactCubicOverlapObstruction CompactCubicSections
open CompactKernelChartTransition KernelJetCarrier
open QuaternionicPhaseCharacter QuaternionicPhaseEmbedding ActualPhaseCharacter

-- The coefficient witness is an actual kernel section at the origin.
example (z : Fin 2 → ℂ) :
    (coordinateEquiv (Pi.single 0 1) : (Fin 2 → ℂ) → ℂ) z =
      kernelSection true 3 (0 : Fin 2 → ℂ) z :=
  congrFun origin_section_identification z

-- At the opposite chart, the affine constant has a nonconstant cubic
-- coefficient. A local zero at y=0 is allowed, outside the chart overlap.
example :
    homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![0, 1, 0] = 0 ∧
    homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![2, 1, 0] = 8 := by
  constructor
  · simpa using (origin_section_charts 0 0).2
  · convert (origin_section_charts 0 2).2 using 1
    norm_num

-- The reciprocal cubic has weight -3; at the quarter its coefficient is i.
-- Real conjugation would instead give -i at that single point.
example : ((Complex.I : ℂ)⁻¹) ^ 3 = Complex.I ∧
    Complex.conjCLE (((Complex.I : ℂ)⁻¹) ^ 3) = -Complex.I := by
  norm_num [Complex.inv_def, Complex.normSq_apply, pow_succ, Complex.conjCLE_apply]

-- The final obstruction assumes no representation law on chart labels
-- and no complex linearity of the real two-dimensional transition.
example (τ : PhaseGroup → (ℂ →L[ℝ] ℂ)ˣ) (hτ : Continuous τ)
    (h : ∀ ζ : unitary ℂ,
      (↑(τ (circleEmbedding ζ)) : ℂ →L[ℝ] ℂ)
        (homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![(ζ : ℂ)⁻¹, 1, 0]) =
      homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![1, (ζ : ℂ), 0]) : False :=
  no_real_transition_for_origin_section τ hτ h

-- The actual Fano slice transports the same single section on the
-- octonionic overlap, without positing a group of unit octonions.
example (τ : OctonionicCircleContraction.Punctured → (ℂ →L[ℝ] ℂ)ˣ)
    (hτ : Continuous τ)
    (h : ∀ ζ : unitary ℂ,
      (↑(τ (OctonionicCircleContraction.embedding (circleEmbedding ζ))) : ℂ →L[ℝ] ℂ)
        (homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![(ζ : ℂ)⁻¹, 1, 0]) =
      homogeneousSection (coordinateEquiv (Pi.single 0 1)) ![1, (ζ : ℂ), 0]) : False :=
  no_octonionic_real_transition_for_origin_section τ hτ h

#print axioms origin_section_identification
#print axioms origin_section_charts
#print axioms no_real_transition_for_origin_section
#print axioms no_octonionic_real_transition_for_origin_section
