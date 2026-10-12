import Drk.Papers.NoFreeParameters.BoundaryScalarObstruction
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp

noncomputable section

open Drk.FPL BoundaryScalarObstruction

private def firstH : QuaternionicBoundaryObstruction.Vertical →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0

private def firstO : OctonionicBoundaryObstruction.Vertical →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0

-- A selected coordinate is a nonzero scalar functional, so it cannot be intrinsic
-- under all of the calculated boundary symmetries.
example : ¬ ∀ q v, firstH (QuaternionicBoundaryObstruction.unitQuaternionRotations q v) =
    firstH v := by
  intro h
  have hz := quaternionic_scalar_zero firstH h
  have hh := congrArg (fun r : QuaternionicBoundaryObstruction.Vertical →L[ℝ] ℝ =>
    r (fun _ => 1)) hz
  norm_num [firstH] at hh

example : ¬ ∀ b v, firstO (OctonionicBoundaryObstruction.verticalSymmetry b v) =
    firstO v := by
  intro h
  have hz := octonionic_scalar_zero firstO h
  have hh := congrArg (fun r : OctonionicBoundaryObstruction.Vertical →L[ℝ] ℝ =>
    r (fun _ => 1)) hz
  norm_num [firstO] at hh

-- Concrete natural scalar functions: their vertical first derivatives vanish at zero.
-- Their values away from zero show that vanishing derivative does not mean constancy.
example : HasFDerivAt (fun v : QuaternionicBoundaryObstruction.Vertical => pairing v v)
    (0 : QuaternionicBoundaryObstruction.Vertical →L[ℝ] ℝ) 0 := by
  apply quaternionic_hasFDerivAt_zero
  · simp only [pairing, Fin.sum_univ_succ]
    fun_prop
  · intro q v
    exact quaternionic_preserves_pairing q v v

example : HasFDerivAt (fun v : OctonionicBoundaryObstruction.Vertical => pairing v v)
    (0 : OctonionicBoundaryObstruction.Vertical →L[ℝ] ℝ) 0 := by
  apply octonionic_hasFDerivAt_zero
  · simp only [pairing, Fin.sum_univ_succ]
    fun_prop
  · intro b v
    exact OctonionicBoundaryObstruction.vertical_preserves_gram b v v

example : pairing (fun _ : Fin 3 => 1) (fun _ => 1) = 3 := by
  norm_num [pairing]

example : pairing (fun _ : Fin 7 => 1) (fun _ => 1) = 7 := by
  norm_num [pairing]

-- A scalar invariant on the second layer annihilates actual horizontal brackets.
example {m : ℕ} (r : QuaternionicBoundaryObstruction.Vertical →L[ℝ] ℝ)
    (hinv : ∀ q v, r (QuaternionicBoundaryObstruction.unitQuaternionRotations q v) = r v)
    (x y : QuaternionicBoundaryObstruction.Horizontal m) :
    r (QuaternionicBoundaryObstruction.bracket x y) = 0 := by
  simp only [quaternionic_scalar_zero r hinv, ContinuousLinearMap.zero_apply]

example (r : OctonionicBoundaryObstruction.Vertical →L[ℝ] ℝ)
    (hinv : ∀ b v, r (OctonionicBoundaryObstruction.verticalSymmetry b v) = r v)
    (x y : OctonionicBoundaryObstruction.Horizontal) :
    r (OctonionicBoundaryObstruction.beta x y) = 0 := by
  simp only [octonionic_scalar_zero r hinv, ContinuousLinearMap.zero_apply]

#print axioms coefficients_represents
#print axioms pairing_ext
#print axioms coefficients_fixed
#print axioms linear_scalar_zero
#print axioms quaternionic_preserves_pairing
#print axioms quaternionic_scalar_zero
#print axioms octonionic_scalar_zero
#print axioms derivative_invariant_at_zero
#print axioms quaternionic_derivative_zero
#print axioms octonionic_derivative_zero
#print axioms quaternionic_hasFDerivAt_zero
#print axioms octonionic_hasFDerivAt_zero
