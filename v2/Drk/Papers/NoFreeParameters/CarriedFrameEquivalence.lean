import Drk.Papers.NoFreeParameters.ActualSuccessorCovariance

/-!
Unique change of coordinates between carried frames in the constructed C2 model.

A unit anchor and unit determinant phase calculate a whole unitary frame. Two
such carried frames therefore determine exactly one unitary coordinate change
mapping the anchor and its determinant phase. The shared return transforms by
conjugation under that same change of coordinates.

The carried phase is the determinant of the frame. It is not the determinant of
the shared return, whose determinant is already proved to equal one. This result
compares two C2 carried frames; it neither selects dimension two nor identifies
all solutions of the complete DRK datum with this construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CarriedFrameEquivalence

open Matrix CarriedAnchorFrame GlobalReturnSuccessor ActualSuccessorCovariance
open KernelJetCarrier

/-- The target frame composed with the inverse of the source frame. -/
-- Review role: SUPPORT | CarriedFrameEquivalence.coordinateChange
def coordinateChange (δ : ℂ) (u : Vec) (δ' : ℂ) (u' : Vec) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  frame δ' u' * (frame δ u).conjTranspose

/-- The coordinate change maps the complete calculated frame. -/
-- Review role: BRIDGE | CarriedFrameEquivalence.coordinateChange_frame
theorem coordinateChange_frame {δ δ' : ℂ} {u u' : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1) :
    coordinateChange δ u δ' u' * frame δ u = frame δ' u' := by
  rw [coordinateChange, mul_assoc, frame_unitary hδ hu, mul_one]

/-- Unit carried frames give a unitary coordinate change. -/
-- Review role: BRIDGE | CarriedFrameEquivalence.coordinateChange_unitary
theorem coordinateChange_unitary {δ δ' : ℂ} {u u' : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hδ' : ‖δ'‖ = 1) (hu' : ∑ i, Complex.normSq (u' i) = 1) :
    (coordinateChange δ u δ' u').conjTranspose * coordinateChange δ u δ' u' = 1 := by
  rw [coordinateChange, conjTranspose_mul, conjTranspose_conjTranspose]
  calc
    _ = frame δ u * ((frame δ' u').conjTranspose * frame δ' u') *
        (frame δ u).conjTranspose := by noncomm_ring
    _ = 1 := by
      rw [frame_unitary hδ' hu', mul_one, mul_eq_one_comm.mp (frame_unitary hδ hu)]

private theorem frame_anchor (δ : ℂ) (u : Vec) :
    (frame δ u).mulVec (![1, 0] : Vec) = u := by
  ext i
  fin_cases i <;> simp [frame, mulVec, dotProduct, Fin.sum_univ_two]

/-- The first column is transported to the target anchor. -/
-- Review role: BRIDGE | CarriedFrameEquivalence.coordinateChange_anchor
theorem coordinateChange_anchor {δ δ' : ℂ} {u u' : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1) :
    (coordinateChange δ u δ' u').mulVec u = u' := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    M.mulVec (![1, 0] : Vec)) (coordinateChange_frame (δ' := δ') (u' := u') hδ hu)
  simpa only [← mulVec_mulVec, frame_anchor] using h

/-- The determinant of the coordinate change transports the carried phase. -/
-- Review role: BRIDGE | CarriedFrameEquivalence.coordinateChange_det
theorem coordinateChange_det {δ δ' : ℂ} {u u' : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hu' : ∑ i, Complex.normSq (u' i) = 1) :
    (coordinateChange δ u δ' u').det * δ = δ' := by
  have h := congrArg Matrix.det
    (coordinateChange_frame (δ' := δ') (u' := u') hδ hu)
  simpa only [det_mul, frame_det δ hu, frame_det δ' hu'] using h

/-- Companion uniqueness, already proved in the covariance theorem, transports
the second column as soon as the anchor and determinant phase are transported. -/
-- Review role: SUPPORT | CarriedFrameEquivalence.frame_unitary_covariance
theorem frame_unitary_covariance (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (δ : ℂ) (u : Vec)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    frame (U.det * δ) (U.mulVec u) = U * frame δ u := by
  have hc := companion_unitary_covariance U hU δ u hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, hc, mul_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- The anchor and carried phase determine the unitary coordinate change
uniquely; the companion is not an independent transport hypothesis. -/
-- Review role: MAIN | CarriedFrameEquivalence.coordinateChange_unique
theorem coordinateChange_unique {δ δ' : ℂ} {u u' : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hanchor : U.mulVec u = u') (hphase : U.det * δ = δ') :
    U = coordinateChange δ u δ' u' := by
  have hframe : U * frame δ u = frame δ' u' := by
    rw [← frame_unitary_covariance U hU δ u hu, hphase, hanchor]
  calc
    U = U * (frame δ u * (frame δ u).conjTranspose) := by
      rw [mul_eq_one_comm.mp (frame_unitary hδ hu), mul_one]
    _ = (U * frame δ u) * (frame δ u).conjTranspose := by rw [mul_assoc]
    _ = coordinateChange δ u δ' u' := by rw [hframe]; rfl

/-- Existence and uniqueness hold for every pair of unit carried frames. -/
-- Review role: MAIN | CarriedFrameEquivalence.existsUnique_coordinateChange
theorem existsUnique_coordinateChange {δ δ' : ℂ} {u u' : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hδ' : ‖δ'‖ = 1) (hu' : ∑ i, Complex.normSq (u' i) = 1) :
    ∃! U : Matrix (Fin 2) (Fin 2) ℂ,
      U.conjTranspose * U = 1 ∧ U.mulVec u = u' ∧ U.det * δ = δ' := by
  refine ⟨coordinateChange δ u δ' u',
    ⟨coordinateChange_unitary hδ hu hδ' hu', coordinateChange_anchor hδ hu,
      coordinateChange_det hδ hu hu'⟩, ?_⟩
  intro U hU
  exact coordinateChange_unique hδ hu U hU.1 hU.2.1 hU.2.2

/-- The same change of coordinates conjugates the regenerated shared return. -/
-- Review role: BRIDGE | CarriedFrameEquivalence.sharedReturn_coordinateChange
theorem sharedReturn_coordinateChange {δ δ' : ℂ} {u u' : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hδ' : ‖δ'‖ = 1) (hu' : ∑ i, Complex.normSq (u' i) = 1) :
    sharedReturn δ' u' = coordinateChange δ u δ' u' * sharedReturn δ u *
      (coordinateChange δ u δ' u').conjTranspose := by
  have h := sharedReturn_covariance (coordinateChange δ u δ' u')
    (coordinateChange_unitary hδ hu hδ' hu') δ u hu
  rwa [coordinateChange_det hδ hu hu', coordinateChange_anchor hδ hu] at h

/-- Changing from a unit carried frame to itself is the identity. -/
-- Review role: SUPPORT | CarriedFrameEquivalence.coordinateChange_self
theorem coordinateChange_self {δ : ℂ} {u : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1) :
    coordinateChange δ u δ u = 1 :=
  mul_eq_one_comm.mp (frame_unitary hδ hu)

/-- Consecutive coordinate changes compose, with no residual phase multiplier. -/
-- Review role: SUPPORT | CarriedFrameEquivalence.coordinateChange_comp
theorem coordinateChange_comp (δ δ' δ'' : ℂ) (u u' u'' : Vec)
    (hδ' : ‖δ'‖ = 1) (hu' : ∑ i, Complex.normSq (u' i) = 1) :
    coordinateChange δ' u' δ'' u'' * coordinateChange δ u δ' u' =
      coordinateChange δ u δ'' u'' := by
  unfold coordinateChange
  calc
    _ = frame δ'' u'' * ((frame δ' u').conjTranspose * frame δ' u') *
        (frame δ u).conjTranspose := by noncomm_ring
    _ = _ := by rw [frame_unitary hδ' hu', mul_one]

end Drk.FPL.CarriedFrameEquivalence
