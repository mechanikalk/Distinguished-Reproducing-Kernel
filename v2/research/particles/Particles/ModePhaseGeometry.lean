import Particles.FullModeCycle

/-! Geometric right translations and the actual four-cycle on the retained
full carrier frame. These maps are constructed on the existing mode orbit. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModePhaseGeometry
open Particles.UnitaryTools Particles.ModeReconstruction Particles.AdmittedAction
open Drk.FPL

def J : U FrameIndex := ⟨!![0, 1; -1, 0], by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]⟩

def q : U CarrierIndex := SharedCarrierFrame.carrier J

variable (Index : Type*)

theorem frame_next_right (s : AdmittedState true Index) :
    frame true Index (nextState true Index s) = frame true Index s * J := by
  rw [FullModeCycle.frame_next]
  apply Subtype.ext
  change (GlobalReturnSuccessor.stateGenerator s.val) * (frame true Index s).val =
    (frame true Index s).val * J.val
  rw [HilbertPolya.NativeReturnResolvent.stateGenerator_eq_frame_quarter]
  change ((frame true Index s).val * J.val * (frame true Index s).val.conjTranspose) *
    (frame true Index s).val = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc,
    show (frame true Index s).val.conjTranspose * (frame true Index s).val = 1 from
      (frame true Index s).property.1, Matrix.mul_one]

theorem successor_fullFrame (m : ModeOrbit.Orbit Index) :
    (ModeOrbit.successor Index m).val.fullFrame = m.val.fullFrame * q := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [ModeOrbit.successor, Equiv.symm_apply_apply]
  change x.1.val * fullFrame true Index (nextState true Index x.2) =
    (x.1.val * fullFrame true Index x.2) * q
  rw [fullFrame, frame_next_right, map_mul]
  exact (mul_assoc _ _ _).symm

def conjugateSpecial (F : U CarrierIndex) (U : SU CarrierIndex) : SU CarrierIndex :=
  ⟨F * U.val * F⁻¹, by
    change det CarrierIndex _ = 1
    simp [show det CarrierIndex U.val = 1 from U.property]⟩

def rightCoordinates (U : SU CarrierIndex) (x : ModeOrbit.Coordinates Index) :
    ModeOrbit.Coordinates Index :=
  (x.1 * conjugateSpecial (fullFrame true Index x.2) U, x.2)

/-- Right multiplication of the actual full carrier frame, with the admitted
state retained. The induced placement still has determinant one. -/
def right (U : SU CarrierIndex) (m : ModeOrbit.Orbit Index) : ModeOrbit.Orbit Index :=
  ModeOrbit.coordinatesEquiv Index
    (rightCoordinates Index U ((ModeOrbit.coordinatesEquiv Index).symm m))

theorem right_fullFrame (U : SU CarrierIndex) (m : ModeOrbit.Orbit Index) :
    (right Index U m).val.fullFrame = m.val.fullFrame * U.val := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [right, Equiv.symm_apply_apply]
  change (x.1.val * (fullFrame true Index x.2 * U.val * (fullFrame true Index x.2)⁻¹)) *
    fullFrame true Index x.2 = (x.1.val * fullFrame true Index x.2) * U.val
  simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem right_state (U : SU CarrierIndex) (m : ModeOrbit.Orbit Index) :
    (right Index U m).val.state = m.val.state := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [right, Equiv.symm_apply_apply]
  rfl

theorem fullFrame_state_injective (m n : ModeOrbit.Orbit Index)
    (hH : m.val.fullFrame = n.val.fullFrame) (hs : m.val.state = n.val.state) : m = n := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  obtain ⟨y, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective n
  have hs' : x.2 = y.2 := Subtype.ext hs
  apply congrArg (ModeOrbit.coordinatesEquiv Index)
  apply Prod.ext
  · apply Subtype.ext
    change x.1.val * fullFrame true Index x.2 = y.1.val * fullFrame true Index y.2 at hH
    rw [hs'] at hH
    exact mul_right_cancel hH
  · exact hs'

theorem right_one (m : ModeOrbit.Orbit Index) : right Index 1 m = m := by
  apply fullFrame_state_injective Index
  · rw [right_fullFrame]; exact mul_one _
  · exact right_state Index 1 m

theorem right_mul (U V : SU CarrierIndex) (m : ModeOrbit.Orbit Index) :
    right Index (U * V) m = right Index V (right Index U m) := by
  apply fullFrame_state_injective Index
  · rw [right_fullFrame, right_fullFrame, right_fullFrame]
    exact (mul_assoc _ _ _).symm
  · simp only [right_state]

theorem right_act (U : SU CarrierIndex) (p : DeterminantComparison.Group)
    (m : ModeOrbit.Orbit Index) :
    right Index U (ModeOrbit.act Index p m) = ModeOrbit.act Index p (right Index U m) := by
  apply fullFrame_state_injective Index
  · rw [right_fullFrame, ModeOrbit.act_data, ModeOrbit.act_data]
    change (p.val.1 * m.val.fullFrame) * U.val = p.val.1 * (right Index U m).val.fullFrame
    rw [right_fullFrame, mul_assoc]
  · rw [right_state, ModeOrbit.act_data, ModeOrbit.act_data]
    change SharedCarrierFrame.act true Index p.val.2 m.val.state =
      SharedCarrierFrame.act true Index p.val.2 (right Index U m).val.state
    rw [right_state]

def rightEquiv (U : SU CarrierIndex) : ModeOrbit.Orbit Index ≃ ModeOrbit.Orbit Index where
  toFun := right Index U
  invFun := right Index U⁻¹
  left_inv m := by rw [← right_mul, mul_inv_cancel, right_one]
  right_inv m := by rw [← right_mul, inv_mul_cancel, right_one]

end Particles.ModePhaseGeometry
