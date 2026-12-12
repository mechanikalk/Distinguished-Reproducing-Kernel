import Drk.Papers.NoFreeParameters.ActualKernelPhaseCovector

/-!
Evaluate the scalar phase energy of the actual horizontal Levi bracket.
This supplies the source-side quantity in a proposed contact pullback:
scalarReadout(Levi(X,Y)) = -8 Im(overlap Y X) on actual horizontals.
The entering anchor and its imaginary multiple give the nonzero value -8.

Transport is calculated for the same whole-state unitary action, including
the produced anchor. The logarithmic phase version uses the literal marker
and keeps the maintained kernel coefficient. No map from this complex
horizontal carrier onto a hypothetical H/O horizontal carrier is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualLeviPhaseEnergy

open Matrix KernelJetCarrier KernelSectionTransport GlobalReturnSuccessor
open IntrinsicPhaseSuccessor ProducedBoundaryResponse ActualSuccessorCovariance
open ActualPrimitiveContraction ActualBoundaryScalarReadout ActualPhaseResponseLine
open ActualKernelPhaseCovector ActualGeneratorSector

variable {compact : Bool} {Index : Type*}

/-- The actual scalar readout evaluated on the calculated boundary bracket. -/
-- Review role: SUPPORT | ActualLeviPhaseEnergy.leviEnergy
def leviEnergy (s : State compact Index) (x y : Vec) : ℝ :=
  scalarReadout s (BoundaryLeviLayer.leviBracket (producedAnchor s) x y)

private theorem scalarReadout_real_smul (s : State compact Index) (a : ℝ) (v : Vec) :
    scalarReadout s (a • v) = a * scalarReadout s v := by
  simp [scalarReadout, realPairing, overlap, Fin.sum_univ_two,
    Complex.real_smul, Complex.mul_re]
  ring

/-- Compute the full source scalar bracket form on its actual horizontals. -/
-- Review role: MAIN | ActualLeviPhaseEnergy.leviEnergy_formula
theorem leviEnergy_formula {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {x y : Vec}
    (hx : overlap x (producedAnchor s) = 0)
    (hy : overlap y (producedAnchor s) = 0) :
    leviEnergy s x y = -8 * (overlap y x).im := by
  rw [leviEnergy, BoundaryLeviLayer.leviBracket_formula _ _ _ hx hy,
    scalarReadout_real_smul, ← actual_response_is_vertical hs, scalarReadout_response hs]
  ring

/-- The SAME entering anchor pair supplies a nonzero scalar bracket energy. -/
-- Review role: MAIN | ActualLeviPhaseEnergy.entering_pair_energy
theorem entering_pair_energy {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    leviEnergy s s.direction (Complex.I • s.direction) = -8 := by
  rw [leviEnergy, BoundaryLeviLayer.leviBracket_unit_horizontal _ _
    (actual_input_horizontal hs) hs.2.2, scalarReadout_real_smul,
    ← actual_response_is_vertical hs, scalarReadout_response hs]
  norm_num

/-- Real bilinear coordinates for the actual horizontal scalar bracket.
The factor -8 is the evaluated source energy, not a chosen normalization. -/
-- Review role: SUPPORT | ActualLeviPhaseEnergy.horizontalEnergyForm
def horizontalEnergyForm : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ where
  toFun z :=
    { toFun := fun w => -8 * (star z * w).im
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp [Complex.real_smul, Complex.mul_im]; ring }
  map_add' z w := by
    ext v
    simp [add_mul]
    ring
  map_smul' a z := by
    ext v
    simp [Complex.real_smul, Complex.mul_im]
    ring

/-- Source coordinates lie in the actual horizontal plane; no bilinearity
of the ambient off-horizontal Levi expression is assumed. -/
-- Review role: BRIDGE | ActualLeviPhaseEnergy.coordinate_energy
theorem coordinate_energy {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (z w : ℂ) :
    leviEnergy s (z • s.direction) (w • s.direction) = horizontalEnergyForm z w := by
  have hh (c : ℂ) : overlap (c • s.direction) (producedAnchor s) = 0 := by
    calc
      overlap (c • s.direction) (producedAnchor s) =
          c * overlap s.direction (producedAnchor s) := by
        simp [overlap, Fin.sum_univ_two]
        ring
      _ = 0 := by rw [actual_input_horizontal hs, mul_zero]
  have hu : overlap s.direction s.direction = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hs.2.2
    simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h
  have hov : overlap (w • s.direction) (z • s.direction) =
      w * star z * overlap s.direction s.direction := by
    simp [overlap, Fin.sum_univ_two, StarMul.star_mul]
    ring
  rw [leviEnergy_formula hs (hh z) (hh w), hov, hu, mul_one, mul_comm w]
  rfl

private theorem overlap_unitary (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (x y : Vec) :
    overlap (U.mulVec x) (U.mulVec y) = overlap x y := by
  have h := overlap_adjoint U.conjTranspose x (U.mulVec y)
  simpa only [conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec] using h

/-- Moving the whole input, its produced point and both horizontal directions
preserves the calculated source energy. -/
-- Review role: MAIN | ActualLeviPhaseEnergy.leviEnergy_transport
theorem leviEnergy_transport (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {x y : Vec}
    (hx : overlap x (producedAnchor s) = 0)
    (hy : overlap y (producedAnchor s) = 0) :
    leviEnergy (transportState compact Index U s) (U.mulVec x) (U.mulVec y) =
      leviEnergy s x y := by
  have hx' : overlap (U.mulVec x)
      (producedAnchor (transportState compact Index U s)) = 0 := by
    rw [producedAnchor_transport U hU hs, overlap_unitary U hU, hx]
  have hy' : overlap (U.mulVec y)
      (producedAnchor (transportState compact Index U s)) = 0 := by
    rw [producedAnchor_transport U hU hs, overlap_unitary U hU, hy]
  rw [leviEnergy_formula (transportState_admitted compact Index U hU hs) hx' hy',
    leviEnergy_formula hs hx hy, overlap_unitary U hU]

/-- The evaluated logarithmic phase on the Levi bracket retains its precise
nonzero kernel-dependent coefficient. -/
-- Review role: MAIN | ActualLeviPhaseEnergy.phase_levi_energy
theorem phase_levi_energy {s : State compact Index}
    (hs : GluedAdmitted compact Index s) {x y : Vec}
    (hx : overlap x (producedAnchor s) = 0)
    (hy : overlap y (producedAnchor s) = 0) :
    actualPhaseCovector s (BoundaryLeviLayer.leviBracket (producedAnchor s) x y) =
      (2 * scalarVelocity compact / baseValue compact) * (overlap y x).im := by
  rw [phaseCovector_from_primitive hs]
  change (-scalarVelocity compact / (4 * baseValue compact)) * leviEnergy s x y = _
  rw [leviEnergy_formula hs hx hy]
  ring

/-- The nonzero phase energy uses the same marker on either signed branch. -/
-- Review role: BRIDGE | ActualLeviPhaseEnergy.entering_pair_phase_energy
theorem entering_pair_phase_energy {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    actualPhaseCovector s (BoundaryLeviLayer.leviBracket (producedAnchor s)
      s.direction (Complex.I • s.direction)) =
      if compact then (-6 / 5 : ℝ) else -2 := by
  rw [phaseCovector_from_primitive hs]
  change (-scalarVelocity compact / (4 * baseValue compact)) *
    leviEnergy s s.direction (Complex.I • s.direction) = _
  rw [entering_pair_energy hs]
  cases compact <;> norm_num [scalarVelocity, baseValue]

end Drk.FPL.ActualLeviPhaseEnergy
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
