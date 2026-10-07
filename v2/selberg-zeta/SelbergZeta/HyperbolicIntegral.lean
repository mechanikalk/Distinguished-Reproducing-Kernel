import SelbergZeta.HyperbolicPlane
import SelbergZeta.IntegralKernel
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-! Instantiate invariant integration for the actual hyperbolic area measure
`dx dy / y²` on the upper half-plane. -/

noncomputable section

open MeasureTheory UpperHalfPlane

namespace SelbergZeta

theorem hyperbolic_smulInvariantMeasure :
    SMulInvariantMeasure (Matrix.SpecialLinearGroup (Fin 2) ℝ) ℍ volume := by
  constructor
  intro g A hA
  change volume ((fun z : ℍ ↦ (Matrix.SpecialLinearGroup.mapGL ℝ g) • z) ⁻¹' A) = volume A
  exact SMulInvariantMeasure.measure_preimage_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) hA

theorem hyperbolic_radial_integralOperator_invariant (Φ : ℝ → ℂ) :
    IsInvariantOperator (G := Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (integralOperator volume (fun z w : ℍ ↦ Φ (pointPairVariable z w))) := by
  letI := hyperbolic_smulInvariantMeasure
  exact integralOperator_invariant volume (radialKernel_invariant Φ)

end SelbergZeta
