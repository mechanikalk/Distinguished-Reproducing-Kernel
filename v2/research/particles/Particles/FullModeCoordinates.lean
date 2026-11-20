import Particles.MatterClassification

/-! Faithful coordinates extracted from the existing full orbit. The linear
carrier below is the coordinate envelope, not a new admission condition or a
particle selection. Both generated returns and the kernel remain recoverable. -/
noncomputable section
set_option autoImplicit false
namespace Particles.FullModeCoordinates
open Particles.UnitaryTools Particles.ModeReconstruction Particles.AdmittedAction
open Particles.MatterRepresentation Drk.FPL

abbrev Placement := Matrix CarrierIndex CarrierIndex ℂ
abbrev Frame := Matrix FrameIndex FrameIndex ℂ
abbrev Space (Index : Type*) := Placement × Frame × Contents Index

variable (Index : Type*)

def readout (m : ModeOrbit.Orbit Index) : Space Index :=
  ((ModeCarrierGeometry.placement m.val).val, m.val.frame.val, m.val.state.content)

theorem readout_place (x : ModeOrbit.Coordinates Index) :
    readout Index (ModeOrbit.coordinatesEquiv Index x) =
      (x.1.val.val, (frame true Index x.2).val, x.2.val.content) := by
  change ((ModeCarrierGeometry.placement (ModeOrbit.place Index x)).val, _, _) = _
  rw [ModeOrbit.placement_place]
  rfl

theorem frame_first_column (s : AdmittedState true Index) (i : FrameIndex) :
    (frame true Index s).val i 0 = s.val.direction i := by
  fin_cases i <;> rfl

/-- The phase, direction, and fixed kernel are recovered from the frame. -/
theorem state_determined (s t : AdmittedState true Index)
    (hf : (frame true Index s).val = (frame true Index t).val)
    (hc : s.val.content = t.val.content) : s = t := by
  apply Subtype.ext
  apply GlobalReturnSuccessor.state_ext
  · exact s.property.1.trans t.property.1.symm
  · exact (frame_determinant true Index s).symm.trans
      ((congrArg Matrix.det hf).trans (frame_determinant true Index t))
  · funext i
    simpa only [frame_first_column] using congrFun (congrFun hf i) 0
  · exact hc

/-- This readout loses no full-mode data, including either generated return. -/
theorem readout_injective : Function.Injective (readout Index) := by
  intro m n h
  obtain ⟨x, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective m
  obtain ⟨y, rfl⟩ := (ModeOrbit.coordinatesEquiv Index).surjective n
  rw [readout_place, readout_place] at h
  congr 1
  apply Prod.ext
  · exact Subtype.ext (Subtype.ext (congrArg Prod.fst h))
  · exact state_determined Index x.2 y.2 (congrArg (fun v => v.2.1) h)
      (congrArg (fun v => v.2.2) h)

/-- Change only retained content after transporting the existing seed frame. -/
def stateWith (F : U FrameIndex) (c : Contents Index) : AdmittedState true Index :=
  let s := ModeTransport.moveState true Index F (seedState true Index)
  ⟨{s.val with content := c}, s.property⟩

theorem frame_seed : frame true Index (seedState true Index) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, seedState, CarriedAnchorFrame.frame, CarriedAnchorFrame.companion]

theorem frame_stateWith (F : U FrameIndex) (c : Contents Index) :
    frame true Index (stateWith Index F c) = F := by
  change frame true Index (ModeTransport.moveState true Index F (seedState true Index)) = F
  rw [ModeTransport.frame_move, frame_seed, mul_one]

def realize (W : SU CarrierIndex) (F : U FrameIndex) (c : Contents Index) :
    ModeOrbit.Orbit Index := ModeOrbit.coordinatesEquiv Index (W, stateWith Index F c)

/-- All and only the original placement/frame constraints occur, independently of content. -/
theorem readout_realize (W : SU CarrierIndex) (F : U FrameIndex) (c : Contents Index) :
    readout Index (realize Index W F c) = (W.val.val, F.val, c) := by
  rw [realize, readout_place, frame_stateWith]
  rfl

/-- Linear extension of the action calculated on actual full modes. -/
def action (p : DeterminantComparison.Group) : Space Index →ₗ[ℂ] Space Index where
  toFun x := (p.val.1.val * x.1 * (SharedCarrierFrame.carrier p.val.2)⁻¹.val,
    p.val.2.val * x.2.1, fun i => comparisonRepresentation p (x.2.2 i))
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add, Matrix.mul_add, Matrix.add_mul]
    · apply Prod.ext
      · exact Matrix.mul_add _ _ _
      · funext i; exact map_add _ _ _
  map_smul' z x := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    · apply Prod.ext
      · exact Matrix.mul_smul _ _ _
      · funext i
        change comparisonRepresentation p (z • x.2.2 i) = z • comparisonRepresentation p (x.2.2 i)
        exact map_smul _ _ _

theorem action_one (x : Space Index) : action Index 1 x = x := by
  apply Prod.ext
  · change (1 : Placement) * x.1 * ((SharedCarrierFrame.carrier 1)⁻¹).val = x.1
    simp
  · apply Prod.ext
    · exact one_mul _
    · funext i; exact LinearEquiv.congr_fun (map_one comparisonRepresentation) (x.2.2 i)

theorem action_mul (p q : DeterminantComparison.Group) (x : Space Index) :
    action Index (p * q) x = action Index p (action Index q x) := by
  apply Prod.ext
  · change (p.val.1.val * q.val.1.val) * x.1 *
      ((SharedCarrierFrame.carrier (p.val.2 * q.val.2))⁻¹).val = _
    rw [map_mul, mul_inv_rev]
    change _ * _ * ((SharedCarrierFrame.carrier q.val.2)⁻¹.val *
      (SharedCarrierFrame.carrier p.val.2)⁻¹.val) = _
    simp only [action, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  · apply Prod.ext
    · exact mul_assoc _ _ _
    · funext i; exact LinearEquiv.congr_fun (map_mul comparisonRepresentation p q) (x.2.2 i)

def representation : DeterminantComparison.Group →* (Space Index ≃ₗ[ℂ] Space Index) where
  toFun p := { action Index p with
    invFun := action Index p⁻¹
    left_inv := fun x => by
      change action Index p⁻¹ (action Index p x) = x
      rw [← action_mul, inv_mul_cancel, action_one]
    right_inv := fun x => by
      change action Index p (action Index p⁻¹ x) = x
      rw [← action_mul, mul_inv_cancel, action_one] }
  map_one' := by ext x : 1; exact action_one Index x
  map_mul' p q := by ext x : 1; exact action_mul Index p q x

theorem readout_equivariant (p : DeterminantComparison.Group) (m : ModeOrbit.Orbit Index) :
    readout Index (ModeOrbit.act Index p m) = representation Index p (readout Index m) := by
  rw [readout, ModeOrbit.act_data, ModeCarrierGeometry.placement_split]
  rfl

theorem covering_kernel_trivial (x : RankPairQuotient.Cover)
    (hx : x ∈ RankPairQuotient.cover.ker) :
    representation Index (RankPairQuotient.cover x) = 1 := by
  rw [show RankPairQuotient.cover x = 1 from hx, map_one]

end Particles.FullModeCoordinates
