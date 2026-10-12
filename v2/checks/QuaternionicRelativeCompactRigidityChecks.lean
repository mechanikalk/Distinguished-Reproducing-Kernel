import Drk.Papers.NoFreeParameters.QuaternionicRelativeCompactRigidity

open Drk.FPL.QuaternionicRelativeCompactRigidity
open Drk.FPL.QuaternionicRelativePrimitive
open Drk.FPL.QuaternionicCoordinateRestriction
open Drk.FPL.QuaternionicGeneratorContraction
open Quaternion

-- Both real quarter turns remain genuine full-valued returns.
example (x y : Vec) :
    compactKernel (quarter 1 x) (quarter 1 y) = compactKernel x y ∧
    compactKernel (quarter (-1) x) (quarter (-1) y) = compactKernel x y := by
  exact ⟨(quarter_compact_return_iff 1).mpr (Or.inl rfl) x y,
    (quarter_compact_return_iff (-1)).mpr (Or.inr rfl) x y⟩

-- A unit quaternion alone is not sufficient for the other ordered kernel.
example : normSq iUnit = 1 ∧
    ¬ (∀ x y : Vec, compactKernel (quarter iUnit x) (quarter iUnit y) = compactKernel x y) := by
  constructor
  · norm_num [iUnit, normSq_def']
  · rw [quarter_compact_return_iff]
    rintro (h | h) <;>
      have hi := congrArg (fun q : ℍ => q.imI) h <;> norm_num [iUnit] at hi

-- Return itself supplies the unit restriction; a real nonunit is rejected.
example : ¬ (∀ x y : Vec,
    compactKernel (quarter ((2 : ℝ) : ℍ) x) (quarter ((2 : ℝ) : ℍ) y) = compactKernel x y) := by
  rw [quarter_compact_return_iff]
  rintro (h | h) <;>
    have hr := congrArg (fun q : ℍ => q.re) h <;> norm_num at hr

-- The exact same unit phase family returns the inverse kernel for every t,
-- while the compact return already fails at its i quarter phase.
example (t : ℝ) (x y : Vec) :
    inverseKernel (quarter (phaseCurve iUnit 1 t) x)
      (quarter (phaseCurve iUnit 1 t) y) = inverseKernel x y := by
  apply phase_inverse_kernel_return
  · rfl
  · norm_num [iUnit, normSq_def']
  · simp

example : ¬ (∀ t : ℝ, ∀ x y : Vec,
    compactKernel (quarter (phaseCurve iUnit 1 t) x)
      (quarter (phaseCurve iUnit 1 t) y) = compactKernel x y) :=
  phase_compact_return_impossible iUnit 1 rfl

#print axioms Drk.FPL.QuaternionicRelativeCompactRigidity.quarter_compact_return_iff
#print axioms Drk.FPL.QuaternionicRelativeCompactRigidity.phase_compact_return_impossible
