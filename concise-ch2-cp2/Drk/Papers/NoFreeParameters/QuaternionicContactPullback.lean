import Drk.Papers.NoFreeParameters.QuaternionicPhaseEmbedding
import Drk.Papers.NoFreeParameters.QuaternionicPrimitiveEnergyTransport
import Drk.Papers.NoFreeParameters.ActualLeviPhaseEnergy

/-!
A contact-form calculation on the standard complex slice of the quaternionic
horizontal carrier. The scalarized quaternionic bracket pulls back exactly to
the complex imaginary Hermitian pairing, with nonzero value on `(1,i)`.

This pullback is neither coverage of the quaternionic horizontal carrier nor
lifting of its full isotropy. A genuine radial-point-fixing quaternionic
boundary symmetry moves the slice out of itself. Thus a scalar contact
pullback alone does not supply the symmetry lifting required to transfer
scalar bracket pinning. This is a local implication diagnostic, not a
quaternionic solution or counterexample to the full reproductive datum.
-/

noncomputable section
namespace Drk.FPL.QuaternionicContactPullback

open Quaternion QuaternionicBoundaryObstruction QuaternionicGeneratorContraction
  QuaternionicPhaseEmbedding QuaternionicPrimitiveEnergyTransport

local notation "ℍ" => Quaternion ℝ

/-- The complex horizontal slice, with its actual real-linear structure. -/
-- Review role: SUPPORT | QuaternionicContactPullback.horizontalMap
def horizontalMap : ℂ →ₗ[ℝ] ℍ where
  toFun := complexScalar
  map_add' := map_add complexScalar
  map_smul' r z := by
    apply Quaternion.ext <;> simp [complexScalar, Complex.real_smul]

/-- The scalar contact pullback retains the full imaginary-quaternion value. -/
-- Review role: MAIN | QuaternionicContactPullback.bracket_pullback
theorem bracket_pullback (z w : ℂ) :
    beta (horizontalMap z) (horizontalMap w) = ![(star z * w).im, 0, 0] := by
  rw [beta_apply]
  funext a
  fin_cases a <;>
    simp [horizontalMap, complexScalar, imaginary, Complex.mul_im]

/-- Selecting the first vertical component gives the complex Levi scalar. -/
-- Review role: MAIN | QuaternionicContactPullback.scalar_energy_pullback
theorem scalar_energy_pullback (z w : ℂ) :
    scalarReadout ![1, 0, 0] (beta (horizontalMap z) (horizontalMap w)) =
      (star z * w).im := by
  rw [bracket_pullback]
  simp [scalarReadout, Fin.sum_univ_three]

/-- The actual construction's unhalved contraction supplies this exact factor
of -8; no rescaling of its kernel or produced section is made. -/
-- Review role: MAIN | QuaternionicContactPullback.actual_energy_pullback
theorem actual_energy_pullback {compact : Bool} {Index : Type*}
    {s : GlobalReturnSuccessor.State compact Index}
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (z w : ℂ) :
    (-8 : ℝ) * scalarReadout ![1, 0, 0]
        (beta (horizontalMap z) (horizontalMap w)) =
      ActualLeviPhaseEnergy.leviEnergy s (z • s.direction) (w • s.direction) := by
  rw [scalar_energy_pullback, ActualLeviPhaseEnergy.coordinate_energy hs]
  rfl

/-- The same inclusion preserves the real horizontal metric. -/
-- Review role: MAIN | QuaternionicContactPullback.metric_pullback
theorem metric_pullback (z w : ℂ) :
    horizontalGram (fun _ : Fin 1 => horizontalMap z)
      (fun _ => horizontalMap w) = (star z * w).re := by
  simp [horizontalGram, horizontalMap, complexScalar, Complex.mul_re]

/-- The pulled-back contact scalar has a genuine nonzero bracket value. -/
-- Review role: BRIDGE | QuaternionicContactPullback.scalar_energy_nonzero
theorem scalar_energy_nonzero :
    scalarReadout ![1, 0, 0]
      (beta (horizontalMap 1) (horizontalMap Complex.I)) = 1 := by
  rw [scalar_energy_pullback]
  simp

/-- A complex slice does not cover the quaternionic horizontal carrier. -/
-- Review role: DIAGNOSTIC | QuaternionicContactPullback.horizontalMap_not_surjective
theorem horizontalMap_not_surjective : ¬ Function.Surjective horizontalMap := by
  intro h
  obtain ⟨z, hz⟩ := h jUnit
  have hj := congrArg (fun x : ℍ => x.imJ) hz
  norm_num [horizontalMap, complexScalar, jUnit] at hj

/-- The radial-point-fixing quaternionic rotation sends the selected i to -k. -/
-- Review role: DIAGNOSTIC | QuaternionicContactPullback.unitJ_moves_imaginary
theorem unitJ_moves_imaginary :
    conjugation unitJ (horizontalMap Complex.I) = -kUnit := by
  have hi : horizontalMap Complex.I = pure ![1, 0, 0] := by
    apply Quaternion.ext <;> simp [horizontalMap, complexScalar, QuaternionicBoundaryObstruction.pure]
  rw [hi, ← pure_verticalAction unitJ unitJ_normSq, unitJ_verticalAction]
  apply Quaternion.ext <;>
    norm_num [QuaternionicBoundaryObstruction.pure, kUnit, VerticalRotationObstruction.rotation_apply,
      Matrix.cons_val_two, Fin.ext_iff]

/-- No complex vector represents this transported horizontal direction. -/
-- Review role: DIAGNOSTIC | QuaternionicContactPullback.unitJ_moves_outside_slice
theorem unitJ_moves_outside_slice :
    conjugation unitJ (horizontalMap Complex.I) ∉ LinearMap.range horizontalMap := by
  rintro ⟨z, hz⟩
  rw [unitJ_moves_imaginary] at hz
  have hk := congrArg (fun x : ℍ => x.imK) hz
  norm_num [horizontalMap, complexScalar, kUnit] at hk

/-- Even an arbitrary function on the source slice cannot lift this candidate
symmetry, so a contact pullback cannot supply full transport equivariance. -/
-- Review role: DIAGNOSTIC | QuaternionicContactPullback.no_unitJ_lift
theorem no_unitJ_lift :
    ¬ ∃ U : ℂ → ℂ, ∀ z,
      conjugation unitJ (horizontalMap z) = horizontalMap (U z) := by
  rintro ⟨U, hU⟩
  exact unitJ_moves_outside_slice ⟨U Complex.I, (hU Complex.I).symm⟩

/-- On the same two slice vectors the candidate rotation changes the fixed
scalar bracket from one to zero; only the vector-valued bracket is covariant. -/
-- Review role: DIAGNOSTIC | QuaternionicContactPullback.transported_scalar_energy_zero
theorem transported_scalar_energy_zero :
    scalarReadout ![1, 0, 0]
      (beta (conjugation unitJ (horizontalMap 1))
        (conjugation unitJ (horizontalMap Complex.I))) = 0 := by
  have h1 : horizontalMap (1 : ℂ) = (1 : ℍ) := rfl
  have hfix : conjugation unitJ (1 : ℍ) = 1 := by
    simpa using conjugation_fixes_real unitJ unitJ_normSq 1
  rw [h1, hfix, unitJ_moves_imaginary]
  norm_num [beta_apply, scalarReadout, imaginary, kUnit, Fin.sum_univ_three,
    Matrix.cons_val_two]

end Drk.FPL.QuaternionicContactPullback
