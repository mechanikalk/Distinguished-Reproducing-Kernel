import Drk.Papers.NoFreeParameters.QuaternionicCubicMetricAudit

/-! This comparison satisfies positive real Gram, adjoint contraction, the
cubic diagonal, and full unit-quaternion right-action covariance. It changes
the off-diagonal scalar law and is not a full DRK realization. Diagonal
agreement is not asserted to identify the full geometric metric or phase. -/

noncomputable section
open Drk.FPL Drk.FPL.QuaternionicCubicMetricAudit Quaternion
open scoped InnerProductSpace BigOperators

example (q : ℍ) : ⟪feature q, feature q⟫_ℝ = (1 + normSq q) ^ 3 := by
  rw [feature_gram, diagonal]

example (q r : ℍ) (a : ℝ) :
    evaluation q ((evaluation r).adjoint a) = kernel q r * a :=
  evaluation_contraction q r a

-- The old seven-probe coefficient vector has positive energy for this DIFFERENT kernel.
example : (∑ a : Fin 7, ∑ b : Fin 7,
    QuaternionicCubicPositivity.coefficient a * QuaternionicCubicPositivity.coefficient b *
      kernel (QuaternionicCubicPositivity.probe a) (QuaternionicCubicPositivity.probe b)) =
      (27 / 4 : ℝ) := by
  norm_num [kernel, QuaternionicCubicPositivity.coefficient,
    QuaternionicCubicPositivity.probe, QuaternionicGeneratorContraction.iUnit,
    QuaternionicGeneratorContraction.jUnit, QuaternionicGeneratorContraction.kUnit,
    Quaternion.normSq_def', Fin.sum_univ_succ]

example (b : ℍ) (hb : normSq b = 1) (q r : ℍ) :
    kernel (QuaternionicBoundaryObstruction.horizontalAction 1 b hb (fun _ => q) 0)
      (QuaternionicBoundaryObstruction.horizontalAction 1 b hb (fun _ => r) 0) =
        kernel q r := horizontalAction_covariance b hb q r

-- The same imaginary direction has the same REAL first jet in the literal cubic.
example :
    HasDerivAt (fun t : ℝ => kernel (t • QuaternionicGeneratorContraction.iUnit) 1) 0 0 ∧
    HasDerivAt (fun t : ℝ =>
      (QuaternionicCubicPositivity.powerKernel 3
        (t • QuaternionicGeneratorContraction.iUnit) 1).re) 0 0 := by
  constructor
  · simpa [QuaternionicGeneratorContraction.iUnit] using
      first_real_jet QuaternionicGeneratorContraction.iUnit 1
  · have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 3)
    convert h using 1
    · funext t
      simp [QuaternionicCubicPositivity.powerKernel,
        QuaternionicGeneratorContraction.iUnit, pow_succ]
      ring
    · norm_num

example :
    let q : ℍ := ⟨1 / 2, 0, 0, 0⟩
    let r : ℍ := ⟨0, 1 / 2, 0, 0⟩
    kernel q r - (QuaternionicCubicPositivity.powerKernel 3 q r).re = (3 / 8 : ℝ) :=
  commuting_line_defect

-- Even though the labels commute, the literal cubic retains a phase that
-- the real comparison kernel does not assert to reproduce.
example :
    let q : ℍ := ⟨1 / 2, 0, 0, 0⟩
    let r : ℍ := ⟨0, 1 / 2, 0, 0⟩
    (QuaternionicCubicPositivity.powerKernel 3 q r).imI = -(47 / 64 : ℝ) := by
  norm_num [QuaternionicCubicPositivity.powerKernel, pow_succ,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

#print axioms feature_gram
#print axioms evaluation_contraction
#print axioms finite_gram_nonnegative
#print axioms diagonal
#print axioms right_unit_covariance
#print axioms horizontalAction_covariance
#print axioms radial_polynomial
#print axioms first_real_jet
#print axioms commuting_line_defect
