import Particles.ModeReconstruction
import Particles.DeterminantComparison

/-! Test the natural separate carrier/frame action on unrestricted data;
derive its restriction to the fully reconstructed modes. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModeTransport
open Particles.UnitaryTools Particles.AdmittedAction Particles.ModeReconstruction
open Drk.FPL

variable (compact : Bool) (Index : Type*)

def moveState (B : U FrameIndex) (s : AdmittedState compact Index) :
    AdmittedState compact Index :=
  ⟨SharedCarrierFrame.act compact Index B s.val, act_admitted compact Index B s.property⟩

theorem moveState_one (s : AdmittedState compact Index) : moveState compact Index 1 s = s :=
  Subtype.ext (SharedCarrierFrame.act_one compact Index s.val)

theorem moveState_mul (B C : U FrameIndex) (s : AdmittedState compact Index) :
    moveState compact Index (B * C) s = moveState compact Index B (moveState compact Index C s) :=
  Subtype.ext (SharedCarrierFrame.act_mul compact Index B C s.val)

theorem frame_move (B : U FrameIndex) (s : AdmittedState compact Index) :
    frame compact Index (moveState compact Index B s) = B * frame compact Index s := by
  apply Subtype.ext
  exact SharedCarrierFrame.frame_covariance B s.val.phase s.val.direction s.property.2.2

theorem fullFrame_move (B : U FrameIndex) (s : AdmittedState compact Index) :
    fullFrame compact Index (moveState compact Index B s) =
      SharedCarrierFrame.carrier B * fullFrame compact Index s := by
  unfold fullFrame
  rw [frame_move, map_mul]

theorem tangentReturn_move (B : U FrameIndex) (s : AdmittedState compact Index) :
    tangentReturn compact Index (moveState compact Index B s) =
      B * tangentReturn compact Index s * B⁻¹ := by
  apply Subtype.ext
  exact ActualSuccessorCovariance.sharedReturn_covariance B.val B.property.1
    s.val.phase s.val.direction s.property.2.2

theorem carrierReturn_move (B : U FrameIndex) (s : AdmittedState compact Index) :
    carrierReturn compact Index (moveState compact Index B s) =
      SharedCarrierFrame.carrier B * carrierReturn compact Index s *
        (SharedCarrierFrame.carrier B)⁻¹ := by
  unfold carrierReturn
  rw [tangentReturn_move, map_mul, map_mul, map_inv]

/-- Each component acts on its declared slots. This is defined before imposing
reconstruction, so preservation of the full mode is a theorem to be tested. -/
def split (p : DeterminantComparison.Pair) (d : Data compact Index) : Data compact Index where
  state := SharedCarrierFrame.act compact Index p.2 d.state
  frame := p.2 * d.frame
  fullFrame := p.1 * d.fullFrame
  tangentReturn := p.2 * d.tangentReturn * p.2⁻¹
  carrierReturn := p.1 * d.carrierReturn * p.1⁻¹

theorem split_one (d : Data compact Index) : split compact Index 1 d = d := by
  apply Data.ext
  · exact SharedCarrierFrame.act_one compact Index d.state
  all_goals simp [split]

theorem split_mul (p q : DeterminantComparison.Pair) (d : Data compact Index) :
    split compact Index (p * q) d = split compact Index p (split compact Index q d) := by
  apply Data.ext
  · exact SharedCarrierFrame.act_mul compact Index p.2 q.2 d.state
  all_goals simp [split, mul_assoc]

@[reducible] def dataAction : MulAction DeterminantComparison.Pair (Data compact Index) where
  smul := split compact Index
  one_smul := split_one compact Index
  mul_smul := split_mul compact Index

/-- Every field, including the entire original state, is carried by the derived shared action. -/
theorem split_reconstruct (B : U FrameIndex) (s : AdmittedState compact Index) :
    split compact Index (SharedCarrierFrame.carrier B, B) (reconstruct compact Index s) =
      reconstruct compact Index (moveState compact Index B s) := by
  apply Data.ext
  · rfl
  · exact (frame_move compact Index B s).symm
  · exact (fullFrame_move compact Index B s).symm
  · exact (tangentReturn_move compact Index B s).symm
  · exact (carrierReturn_move compact Index B s).symm

def move (B : U FrameIndex) (m : Mode compact Index) : Mode compact Index :=
  fromState compact Index (moveState compact Index B (toState compact Index m))

theorem move_data (B : U FrameIndex) (m : Mode compact Index) :
    (move compact Index B m).val =
      split compact Index (SharedCarrierFrame.carrier B, B) m.val := by
  rw [← reconstruct_toState compact Index m, split_reconstruct]
  rfl

theorem move_one (m : Mode compact Index) : move compact Index 1 m = m := by
  simp [move, moveState_one, fromState_toState]

theorem move_mul (B C : U FrameIndex) (m : Mode compact Index) :
    move compact Index (B * C) m = move compact Index B (move compact Index C m) := by
  simp [move, toState_fromState, moveState_mul]

@[reducible] def modeAction : MulAction (U FrameIndex) (Mode compact Index) where
  smul := move compact Index
  one_smul := move_one compact Index
  mul_smul := move_mul compact Index

theorem nextState_move (B : U FrameIndex) (s : AdmittedState compact Index) :
    nextState compact Index (moveState compact Index B s) =
      moveState compact Index B (nextState compact Index s) := by
  apply Subtype.ext
  exact SharedCarrierFrame.successor_equivariant compact Index B s.property

/-- The action intertwines the original dynamics on every reconstructed slot. -/
theorem successor_move (B : U FrameIndex) (m : Mode compact Index) :
    successor compact Index (move compact Index B m) =
      move compact Index B (successor compact Index m) := by
  simp [successor, move, toState_fromState, nextState_move]

end Particles.ModeTransport
