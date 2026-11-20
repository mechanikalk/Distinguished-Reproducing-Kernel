import Drk.Papers.NoFreeParameters.PrimitiveLineFromBoundaryJet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
An admitted variation of the implemented whole state with fixed kernel,
carried phase, and every indexed content section. Its input anchor rotates
in the real plane of the entering and produced anchors. The actual output
anchor has a nonzero horizontal derivative outside its radial/phase normal
plane. This is a construction-specific direction-readout calculation; no
normed whole-State chart or universal DRK counterexample is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualAdmittedAnchorCurve

open Matrix KernelJetCarrier GlobalReturnSuccessor IntrinsicPhaseSuccessor
open CarriedAnchorFrame ProducedBoundaryResponse ActualBoundaryScalarReadout
open ActualBoundaryPhasePlane ActualGeneratorSector

variable {compact : Bool} {Index : Type*}

/-- Rotate the anchor while retaining every other whole-state field. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.anchorCurve
def anchorCurve (s : State compact Index) (t : ℝ) : State compact Index :=
  { s with direction := Real.cos t • s.direction + Real.sin t • producedAnchor s }

/-- The curve starts at the original state. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.anchorCurve_zero
private theorem anchorCurve_zero (s : State compact Index) : anchorCurve s 0 = s := by
  simp [anchorCurve]

/-- The kernel, phase and every indexed section are retained, and the base is s. -/
-- Review role: BRIDGE | ActualAdmittedAnchorCurve.anchorCurve_preserves_packet
theorem anchorCurve_preserves_packet (s : State compact Index) (t : ℝ) :
    anchorCurve s 0 = s ∧ (anchorCurve s t).kernelIn = s.kernelIn ∧
      (anchorCurve s t).phase = s.phase ∧ (anchorCurve s t).content = s.content :=
  ⟨anchorCurve_zero s, rfl, rfl, rfl⟩

/-- The maintained Hermitian self-pairing of a unit direction is one. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.overlap_unit
private theorem overlap_unit {u : Vec} (hu : ∑ i, Complex.normSq (u i) = 1) :
    overlap u u = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) hu
  simpa [overlap, Complex.normSq_eq_conj_mul_self, mul_comm] using h

/-- Hermitian symmetry uses the same coordinate pairing. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.overlap_swap
private theorem overlap_swap (u v : Vec) : overlap u v = star (overlap v u) := by
  simp [overlap, mul_comm]

/-- Expand the real anchor rotation in the maintained pairing. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.overlap_combination
private theorem overlap_combination (a b : ℝ) (u q : Vec) :
    overlap (a • u + b • q) (a • u + b • q) =
      (a : ℂ) ^ 2 * overlap u u + (a : ℂ) * b * overlap u q +
        (a : ℂ) * b * overlap q u + (b : ℂ) ^ 2 * overlap q q := by
  simp [overlap, Fin.sum_univ_two, Complex.real_smul]
  ring

/-- Unit length is maintained along the entire anchor curve. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.anchorCurve_unit
private theorem anchorCurve_unit {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    ∑ i, Complex.normSq ((anchorCurve s t).direction i) = 1 := by
  have huq : overlap s.direction (producedAnchor s) = 0 := actual_input_horizontal hs
  have hqu : overlap (producedAnchor s) s.direction = 0 := by
    rw [overlap_swap, huq, star_zero]
  have hself : overlap (anchorCurve s t).direction (anchorCurve s t).direction = 1 := by
    change overlap (Real.cos t • s.direction + Real.sin t • producedAnchor s)
      (Real.cos t • s.direction + Real.sin t • producedAnchor s) = 1
    rw [overlap_combination, overlap_unit hs.2.2,
      overlap_unit (producedAnchor_normSq hs), huq, hqu]
    norm_cast
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h := congrArg Complex.re hself
  simpa [overlap, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re] using h

/-- Actual admission places no additional restriction on the retained content. -/
-- Review role: BRIDGE | ActualAdmittedAnchorCurve.anchorCurve_admitted
theorem anchorCurve_admitted {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    GluedAdmitted compact Index (anchorCurve s t) :=
  ⟨hs.1, hs.2.1, anchorCurve_unit hs t⟩

/-- The constructed companion preserves real linear combinations. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.companion_real_combination
private theorem companion_real_combination (δ : ℂ) (a b : ℝ) (u q : Vec) :
    companion δ (a • u + b • q) = a • companion δ u + b • companion δ q := by
  ext i
  fin_cases i <;> simp [companion, Complex.real_smul] <;> ring

/-- A unit carried phase makes the companion square negative identity. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.companion_twice
private theorem companion_twice {δ : ℂ} (hδ : ‖δ‖ = 1) (u : Vec) :
    companion δ (companion δ u) = -u := by
  have hd : δ * (starRingEnd ℂ) δ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hδ]
    norm_num
  ext i
  fin_cases i <;> simp [companion, ← mul_assoc, hd]

/-- Evaluate the actual successor direction using its existing companion formula. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.producedAnchor_eq_neg_companion
private theorem producedAnchor_eq_neg_companion {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    producedAnchor s = -companion s.phase s.direction := own_direction hs.2.2

/-- The companion at the produced anchor recovers the entering anchor. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.companion_produced
private theorem companion_produced {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    companion s.phase (producedAnchor s) = s.direction := by
  rw [producedAnchor_eq_neg_companion hs]
  have hn (δ : ℂ) (u : Vec) : companion δ (-u) = -companion δ u := by
    ext i
    fin_cases i <;> simp [companion]
  rw [hn, companion_twice hs.2.1, neg_neg]

/-- The actual regenerated successor is evaluated before differentiating. -/
-- Review role: MAIN | ActualAdmittedAnchorCurve.producedAnchor_anchorCurve
theorem producedAnchor_anchorCurve {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    producedAnchor (anchorCurve s t) =
      Real.cos t • producedAnchor s - Real.sin t • s.direction := by
  rw [producedAnchor_eq_neg_companion (anchorCurve_admitted hs t)]
  change -companion s.phase (Real.cos t • s.direction + Real.sin t • producedAnchor s) = _
  rw [companion_real_combination, companion_produced hs,
    producedAnchor_eq_neg_companion hs]
  module

/-- The actual output derivative is horizontal and nonzero, with phase/content fixed. -/
-- Review role: MAIN | ActualAdmittedAnchorCurve.producedAnchor_anchorCurve_derivative
theorem producedAnchor_anchorCurve_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt (fun t : ℝ => producedAnchor (anchorCurve s t)) (-s.direction) 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const (producedAnchor s)).sub
    ((Real.hasDerivAt_sin 0).smul_const s.direction)
  simpa only [producedAnchor_anchorCurve hs, Real.sin_zero, neg_zero, zero_smul,
    Real.cos_zero, one_smul, zero_sub] using h

/-- The entering horizontal direction lies outside the produced normal plane. -/
-- Review role: SUPPORT | ActualAdmittedAnchorCurve.negative_input_outside_actualPlane
private theorem negative_input_outside_actualPlane {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : -s.direction ∉ actualPlane s := by
  intro hv
  rw [actualPlane_eq_phasePlane hs] at hv
  have hp := (mem_phasePlane_iff_normal (producedAnchor_normSq hs)).mp hv
    s.direction (actual_input_horizontal hs)
  have hself := overlap_unit hs.2.2
  have hneg : overlap (-s.direction) s.direction = -overlap s.direction s.direction := by
    simp [overlap]
  change (overlap (-s.direction) s.direction).re = 0 at hp
  rw [hneg, hself] at hp
  norm_num at hp

/-- A complete actual family supplies a response outside the normal plane. -/
-- Review role: DIAGNOSTIC | ActualAdmittedAnchorCurve.admitted_horizontal_response_outside_plane
theorem admitted_horizontal_response_outside_plane {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    (∀ t : ℝ, GluedAdmitted compact Index (anchorCurve s t)) ∧
      HasDerivAt (fun t : ℝ => producedAnchor (anchorCurve s t)) (-s.direction) 0 ∧
      Horizontal (producedAnchor s) (-s.direction) ∧
      -s.direction ≠ 0 ∧ -s.direction ∉ actualPlane s := by
  refine ⟨anchorCurve_admitted hs, producedAnchor_anchorCurve_derivative hs, ?_,
    neg_ne_zero.mpr (carried_direction_nonzero compact Index hs.2),
    negative_input_outside_actualPlane hs⟩
  change overlap (-s.direction) (producedAnchor s) = 0
  simpa [overlap] using congrArg Neg.neg (actual_input_horizontal hs)

end Drk.FPL.ActualAdmittedAnchorCurve
