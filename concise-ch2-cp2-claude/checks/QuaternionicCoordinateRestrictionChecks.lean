import Drk.Papers.NoFreeParameters.QuaternionicCoordinateRestriction

noncomputable section
open Quaternion MeasureTheory
open Drk.FPL.QuaternionicCoordinateRestriction

/- The sample is outside the tested line; all its coordinates are retained. -/
example : compactKernel (Pi.single (0 : Fin 2) (⟨0,1/2,0,0⟩ : ℍ))
    ![(⟨0,0,1/3,0⟩ : ℍ), (⟨0,0,0,2⟩ : ℍ)] =
      (⟨37/36,0,0,-37/216⟩ : ℍ) := by
  rw [compact_left_probe]
  ext <;> norm_num [Drk.FPL.QuaternionicWeightedCubicAudit.kernel, normSq_def']

example : inverseKernel (Pi.single (0 : Fin 2) (⟨0,1/2,0,0⟩ : ℍ))
    ![(⟨0,0,1/3,0⟩ : ℍ), (⟨0,0,0,2⟩ : ℍ)] =
      (⟨1296/1369,0,0,216/1369⟩ : ℍ) := by
  rw [inverse_left_probe]
  ext <;> norm_num [Drk.FPL.QuaternionicHardyEndpoint.kernel, normSq_def']

/- The off-axis coordinate still contributes to the actual full diagonal. -/
example : compactKernel (![(0 : ℍ), (⟨0,0,1,0⟩ : ℍ)])
    (![(0 : ℍ), (⟨0,0,1,0⟩ : ℍ)]) = (⟨8,0,0,0⟩ : ℍ) := by
  ext <;> norm_num [compactKernel, Fin.sum_univ_two, normSq_def']

example : inverseKernel (![(0 : ℍ), (⟨0,0,1/2,0⟩ : ℍ)])
    (![(0 : ℍ), (⟨0,0,1/2,0⟩ : ℍ)]) = (⟨64/27,0,0,0⟩ : ℍ) := by
  ext <;> norm_num [inverseKernel, Fin.sum_univ_two, normSq_def']

/- A radius-one constraint on each coordinate is not a total radius-one constraint. -/
example : radius (![(1 : ℍ), 1]) = 2 := by
  norm_num [radius, Fin.sum_univ_two]

/- Empty coordinates give a constant kernel; the nonempty restriction matters. -/
example (p q : Fin 0 → ℍ) :
    (∫ _ : Unit, compactKernel p (fun _ => 0) * compactKernel (fun _ => 0) q
      ∂Measure.dirac ()) = compactKernel p q := by
  simp [compactKernel]

example {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (label : X → Fin 3 → ℍ)
    (hball : ∀ᵐ x ∂μ, radius (label x) ≤ 1)
    (hi : ∀ p q, radius p < 1 → radius q < 1 →
      Integrable (fun x => inverseKernel p (label x) * inverseKernel (label x) q) μ)
    (hr : ∀ p q, radius p < 1 → radius q < 1 →
      (∫ x, inverseKernel p (label x) * inverseKernel (label x) q ∂μ) =
        inverseKernel p q) : False := by
  exact no_inverse_closed_ball_reproduction μ label hball hi hr (by decide)

#print axioms compact_left_probe
#print axioms compact_right_probe
#print axioms inverse_left_probe
#print axioms inverse_right_probe
#print axioms radius_probe
#print axioms coordinate_le_radius
#print axioms no_compact_affine_reproduction
#print axioms inverse_coordinate_boundary
#print axioms inverse_total_radius_moment
#print axioms no_inverse_closed_ball_reproduction
