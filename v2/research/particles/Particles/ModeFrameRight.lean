import Particles.ModePhaseGeometry

/-! Right frame translations on the existing full-mode orbit.  The full carrier
frame and section contents are retained; the placement is adjusted so that the
new frame is again reconstructed from an admitted state. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModeFrameRight
open Particles.UnitaryTools Particles.ModeReconstruction Particles.AdmittedAction
open Particles.FullModeCoordinates Particles.MatterRepresentation

/-- The existing carrier embedding preserves determinant one. -/
def carrierSpecial (V : SU FrameIndex) : SU CarrierIndex :=
  ⟨SharedCarrierFrame.carrier V.val, by
    change det CarrierIndex _ = 1
    simpa only [SharedCarrierFrame.carrier_det] using V.property⟩

variable (Index : Type*)

def rightCoordinates (V : SU FrameIndex) (x : ModeOrbit.Coordinates Index) :
    ModeOrbit.Coordinates Index :=
  (x.1 * ModePhaseGeometry.conjugateSpecial (fullFrame true Index x.2)
      (carrierSpecial V)⁻¹,
    stateWith Index (frame true Index x.2 * V.val) x.2.val.content)

/-- Right multiplication of the frame, retaining full carrier frame and content. -/
def right (V : SU FrameIndex) (m : ModeOrbit.Orbit Index) : ModeOrbit.Orbit Index :=
  ModeOrbit.coordinatesEquiv Index
    (rightCoordinates Index V ((ModeOrbit.coordinatesEquiv Index).symm m))

theorem right_fullFrame (V : SU FrameIndex) (m : ModeOrbit.Orbit Index) :
    (right Index V m).val.fullFrame = m.val.fullFrame := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [right, Equiv.symm_apply_apply]
  change (x.1.val * (fullFrame true Index x.2 *
      (SharedCarrierFrame.carrier V.val)⁻¹ * (fullFrame true Index x.2)⁻¹)) *
      fullFrame true Index (stateWith Index (frame true Index x.2 * V.val)
        x.2.val.content) = x.1.val * fullFrame true Index x.2
  simp only [fullFrame, frame_stateWith, map_mul, mul_assoc,
    inv_mul_cancel_left, inv_mul_cancel, mul_one]

theorem right_frame (V : SU FrameIndex) (m : ModeOrbit.Orbit Index) :
    (right Index V m).val.frame = m.val.frame * V.val := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [right, Equiv.symm_apply_apply]
  exact frame_stateWith Index _ _

theorem right_content (V : SU FrameIndex) (m : ModeOrbit.Orbit Index) :
    (right Index V m).val.state.content = m.val.state.content := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [right, Equiv.symm_apply_apply]
  rfl

/-- These retained fields determine the actual mode, including both returns. -/
theorem fullFrame_frame_content_injective (m n : ModeOrbit.Orbit Index)
    (hH : m.val.fullFrame = n.val.fullFrame)
    (hF : m.val.frame = n.val.frame)
    (hc : m.val.state.content = n.val.state.content) : m = n := by
  apply ModePhaseGeometry.fullFrame_state_injective Index m n hH
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  obtain ⟨y, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective n
  exact congrArg Subtype.val (state_determined Index x.2 y.2
    (congrArg Subtype.val hF) hc)

theorem right_one (m : ModeOrbit.Orbit Index) : right Index 1 m = m := by
  apply fullFrame_frame_content_injective Index
  · exact right_fullFrame Index 1 m
  · rw [right_frame]; exact mul_one _
  · exact right_content Index 1 m

theorem right_mul (V Z : SU FrameIndex) (m : ModeOrbit.Orbit Index) :
    right Index (V * Z) m = right Index Z (right Index V m) := by
  apply fullFrame_frame_content_injective Index
  · simp only [right_fullFrame]
  · rw [right_frame, right_frame, right_frame]
    exact (mul_assoc _ _ _).symm
  · simp only [right_content]

theorem right_act (V : SU FrameIndex) (p : DeterminantComparison.Group)
    (m : ModeOrbit.Orbit Index) :
    right Index V (ModeOrbit.act Index p m) = ModeOrbit.act Index p (right Index V m) := by
  apply fullFrame_frame_content_injective Index
  · rw [right_fullFrame, ModeOrbit.act_data, ModeOrbit.act_data]
    change p.val.1 * m.val.fullFrame = p.val.1 * (right Index V m).val.fullFrame
    rw [right_fullFrame]
  · rw [right_frame, ModeOrbit.act_data, ModeOrbit.act_data]
    change (p.val.2 * m.val.frame) * V.val = p.val.2 * (right Index V m).val.frame
    rw [right_frame, mul_assoc]
  · rw [right_content]
    funext i
    change contents Index (ModeOrbit.act Index p m) i =
      contents Index (ModeOrbit.act Index p (right Index V m)) i
    rw [contents_equivariant, contents_equivariant]
    change comparisonRepresentation p (m.val.state.content i) =
      comparisonRepresentation p ((right Index V m).val.state.content i)
    rw [right_content]

def rightEquiv (V : SU FrameIndex) : ModeOrbit.Orbit Index ≃ ModeOrbit.Orbit Index where
  toFun := right Index V
  invFun := right Index V⁻¹
  left_inv m := by rw [← right_mul, mul_inv_cancel, right_one]
  right_inv m := by rw [← right_mul, inv_mul_cancel, right_one]

theorem carrier_right_frame (U : SU CarrierIndex) (m : ModeOrbit.Orbit Index) :
    (ModePhaseGeometry.right Index U m).val.frame = m.val.frame := by
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  simp only [ModePhaseGeometry.right, Equiv.symm_apply_apply]
  rfl

/-- The two constructed right translations commute on every actual mode. -/
theorem right_carrier (V : SU FrameIndex) (U : SU CarrierIndex)
    (m : ModeOrbit.Orbit Index) :
    right Index V (ModePhaseGeometry.right Index U m) =
      ModePhaseGeometry.right Index U (right Index V m) := by
  apply fullFrame_frame_content_injective Index
  · rw [right_fullFrame, ModePhaseGeometry.right_fullFrame,
      ModePhaseGeometry.right_fullFrame, right_fullFrame]
  · rw [right_frame, carrier_right_frame, carrier_right_frame, right_frame]
  · rw [right_content, ModePhaseGeometry.right_state,
      ModePhaseGeometry.right_state, right_content]

end Particles.ModeFrameRight
