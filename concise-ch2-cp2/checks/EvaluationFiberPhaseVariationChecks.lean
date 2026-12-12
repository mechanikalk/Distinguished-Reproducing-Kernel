import Drk.Papers.NoFreeParameters.EvaluationFiberPhaseVariation

/-! The canonical supplier is tested at degree one on ONE complex coordinate
and at degree five on three coordinates, on both signs. Zero degree and zero
radius correctly have zero response. The last check only identifies one
imaginary readout near zero, not a full kernel or a finite reference carrier. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk.FPL.KernelJetCarrier Drk.FPL.EvaluationFiberPhaseVariation

private def oneDirection : Fin 1 → ℂ := fun _ => 1
private theorem oneDirection_unit : ∑ i, Complex.normSq (oneDirection i) = 1 := by
  simp [oneDirection]

private def thirdDirection : Fin 3 → ℂ := ![0, 0, 1]
private theorem thirdDirection_unit : ∑ i, Complex.normSq (thirdDirection i) = 1 := by
  simp [thirdDirection, Fin.sum_univ_succ]

-- Neither cubic degree nor two complex coordinates is needed.
example (compact : Bool) : HasDerivAt
    (fun t : ℝ => (kernel compact 1 (((1 / 2 : ℝ) : ℂ) • oneDirection)
      (t • (Complex.I • oneDirection))).im) (-1 / 2) 0 := by
  convert canonical_phase_derivative compact 1 oneDirection oneDirection_unit (1 / 2)
    using 1
  norm_num

-- Higher ambient dimension and a different degree retain the same exact sign.
example (compact : Bool) : HasDerivAt
    (fun t : ℝ => (kernel compact 5 (((1 / 2 : ℝ) : ℂ) • thirdDirection)
      (t • (Complex.I • thirdDirection))).im) (-5 / 2) 0 := by
  convert canonical_phase_derivative compact 5 thirdDirection thirdDirection_unit (1 / 2)
    using 1
  norm_num

-- The derivative identity also retains the sterile degree-zero case.
example (compact : Bool) (r : ℝ) : HasDerivAt
    (fun t : ℝ => (kernel compact 0 ((r : ℂ) • oneDirection)
      (t • (Complex.I • oneDirection))).im) 0 0 := by
  simpa using canonical_phase_derivative compact 0 oneDirection oneDirection_unit r

-- A zero radius is also correctly excluded only by the final nonzero premise.
example (compact : Bool) (p : ℕ) : HasDerivAt
    (fun t : ℝ => (kernel compact p ((0 : ℂ) • oneDirection)
      (t • (Complex.I • oneDirection))).im) 0 0 := by
  simpa using canonical_phase_derivative compact p oneDirection oneDirection_unit 0

section OneReadout
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

-- Local equality of ONE imaginary readout supplies the contradiction. No
-- complex value equality away from this curve or candidate dimension is given.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1)
    (U : H ≃ₗᵢ[ℝ] H) (e : X ≃ X) (hfix : e o = o)
    (hnull : ∀ x f, f x = 0 ↔ (U f) (e x) = 0)
    (x : X) (curve : ℝ → X) (hx : e (e x) = x)
    (hcurve : ∀ t, e (e (curve t)) = curve (-t)) (compact : Bool)
    (hidentify : ∀ᶠ t in 𝓝 (0 : ℝ), (RKHS.kernel H x (curve t) 1).im =
      (kernel compact 1 (((1 / 2 : ℝ) : ℂ) • oneDirection)
        (t • (Complex.I • oneDirection))).im) : False := by
  exact no_canonical_variation o hzero U e hfix hnull x curve hx hcurve compact
    1 (by decide) oneDirection oneDirection_unit (1 / 2) (by norm_num) hidentify

end OneReadout

#print axioms imaginary_derivative_zero
#print axioms no_nonzero_variation
#print axioms canonical_phase_derivative
#print axioms no_canonical_variation
