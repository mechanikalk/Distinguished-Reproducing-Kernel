import Drk.Papers.NoFreeParameters.QuaternionicRelativePrimitive

noncomputable section
open Quaternion Drk.FPL
open QuaternionicRelativePrimitive QuaternionicGeneratorContraction QuaternionicBoundaryObstruction
open scoped BigOperators

-- This is the actual full tangent pair, including its calculated right correction.
example (a : ℍ) (x : Vec) :
    quarter a x = ![-star a * x 1, a * x 0] := quarter_formula a x

-- Its inverse and comparison belong to the same pair family.
example (a : ℍ) (ha : normSq a = 1) (x : Vec) : comparison a a x = x :=
  comparison_self a ha x

-- The entire pure unit phase circle preserves the specified full inverse kernel.
example (z a : ℍ) (hz : z.re = 0) (hn : normSq z = 1) (ha : normSq a = 1)
    (t : ℝ) (x y : Vec) :
    QuaternionicCoordinateRestriction.inverseKernel
      (quarter (phaseCurve z a t) x) (quarter (phaseCurve z a t) y) =
      QuaternionicCoordinateRestriction.inverseKernel x y :=
  phase_inverse_kernel_return z a hz hn ha t x y

-- All phase directions start from the same produced boundary anchor.
example (z a : ℍ) : producedAnchor (phaseCurve z a 0) = ![0, a] := by
  rw [phaseCurve_zero, producedAnchor_formula]

-- The actual quaternionic horizontal space has four real directions.
example (a : ℍ) (ha : normSq a = 1) (x : Vec) :
    (∑ i, star (producedAnchor a i) * x i) = 0 ↔ x 1 = 0 :=
  horizontal_at_anchor a ha x

-- Both i and j phase directions have zero FULL contraction at the same anchor.
example : primitiveContraction 1 iUnit = 0 ∧ primitiveContraction 1 jUnit = 0 := by
  constructor
  · exact primitiveContraction_zero iUnit 1 rfl (by norm_num)
  · exact primitiveContraction_zero jUnit 1 rfl (by norm_num)

-- On the complex slice {1,i}, the same actual derivative has nonzero contraction.
example : beta 1 (horizontalVelocity 1 iUnit 1) +
    beta iUnit (horizontalVelocity 1 iUnit iUnit) = ![-2, 0, 0] := by
  simp only [horizontalVelocity_eq iUnit 1 rfl (by norm_num)]
  funext k
  fin_cases k <;> norm_num [beta_apply, imaginary, iUnit]

-- The complementary real directions {j,k} cancel that complex-slice response.
example : beta jUnit (horizontalVelocity 1 iUnit jUnit) +
    beta kUnit (horizontalVelocity 1 iUnit kUnit) = ![2, 0, 0] := by
  simp only [horizontalVelocity_eq iUnit 1 rfl (by norm_num)]
  funext k
  fin_cases k <;> norm_num [beta_apply, imaginary, iUnit, jUnit, kUnit]

-- Zero contraction does not imply zero actual motion of the produced anchor.
example : HasDerivAt (fun t => producedAnchor (phaseCurve iUnit 1 t)) ![0, iUnit] 0 ∧
    (![0, iUnit] : Vec) ≠ 0 := by
  constructor
  · simpa using producedAnchor_derivative iUnit 1
  · simpa using producedAnchor_velocity_nonzero iUnit 1 iUnit_normSq (by norm_num)

-- Three independent imaginary inputs retain distinct velocities at every unit anchor.
example (a : ℍ) (ha : normSq a = 1) : Function.Injective (primitiveVelocity a) :=
  primitiveVelocity_injective a ha

-- The i and j velocities are not even proportional over the real scalars.
example : ¬ ∃ c : ℝ, (![0, jUnit] : Vec) = c • (![0, iUnit] : Vec) := by
  rintro ⟨c, hc⟩
  have h := congrArg (fun x : Vec => (x 1).imJ) hc
  norm_num [iUnit, jUnit] at h

-- Exact inverse return must not be substituted for opposite-order compact return.
example : QuaternionicCoordinateRestriction.compactKernel
    (quarter iUnit ![jUnit, 0]) (quarter iUnit ![1, 0]) = (⟨2, 0, -2, 0⟩ : ℍ) := by
  ext <;> norm_num [QuaternionicCoordinateRestriction.compactKernel, quarter_formula,
    Fin.sum_univ_two, iUnit, jUnit, normSq_def']
example : QuaternionicCoordinateRestriction.compactKernel
    (![jUnit, 0] : Vec) ![1, 0] = (⟨2, 0, 2, 0⟩ : ℍ) := by
  ext <;> norm_num [QuaternionicCoordinateRestriction.compactKernel,
    Fin.sum_univ_two, jUnit, normSq_def']

#print axioms pair_correction_zero
#print axioms quarter_formula
#print axioms quarter_inverse
#print axioms inverse_kernel_return
#print axioms comparison_formula
#print axioms phaseCurve_unit
#print axioms phase_inverse_kernel_return
#print axioms comparison_derivative
#print axioms horizontalVelocity_eq
#print axioms primitiveContraction_zero
#print axioms horizontal_at_anchor
#print axioms horizontal_bracket
#print axioms producedAnchor_derivative
#print axioms producedAnchor_velocity_nonzero
#print axioms primitiveVelocity_injective
