import Concise.CompatibleLogic
import Drk.Papers.NoFreeParameters.CarriedFrameEquivalence

/-!
Draft actual-state transport of the compatible frame logic.
Only the existing admitted state is supplied. Its unit phase and direction
instantiate the concrete frame; no frame or logical covariance law is assumed.
The noncompact context concerns the full signed homogeneous carrier, not three
interior CH2 point rays. All scalar/module and admitted-state substrates remain
explicit. This draft adds no axiom and is not an internal arithmetic certificate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Concise.CH2LogicTransportDraft

open Matrix
open Drk.FPL
open GlobalReturnSuccessor IntrinsicPhaseSuccessor CarriedAnchorFrame
open CompactHomogeneousReturn ActualSuccessorCovariance
open scoped BigOperators


variable {compact : Bool} {Index : Type*}

/-- The actual state-dependent successor extracted from the proposal. -/
def next (s : State compact Index) : State compact Index :=
  (gluedProposal compact Index).successor s

theorem next_admitted {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    GluedAdmitted compact Index (next s) :=
  glued_step_admitted compact Index hs

/-- The eight subspaces are calculated from the carried datum itself. -/
def stateSubspace (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (S : Set (Fin 3)) : Submodule ℂ CompatibleLogic.Carrier :=
  CompatibleLogic.frameSubspace s.phase s.direction hs.2.1 hs.2.2 S

def StateCompatible (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (P : Submodule ℂ CompatibleLogic.Carrier) : Prop :=
  CompatibleLogic.Compatible s.phase s.direction hs.2.1 hs.2.2 P

def stateAtom (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (i : Fin 3) : Submodule ℂ CompatibleLogic.Carrier :=
  CompatibleLogic.frameLine s.phase s.direction hs.2.1 hs.2.2 i

def stateVector (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (i : Fin 3) : CompatibleLogic.Carrier :=
  CompatibleLogic.frameVector s.phase s.direction hs.2.1 hs.2.2 i

theorem admitted_context_eight (s : State compact Index)
    (hs : GluedAdmitted compact Index s) :
    Nat.card {P : Submodule ℂ CompatibleLogic.Carrier // StateCompatible s hs P} = 8 :=
  CompatibleLogic.context_has_eight_subspaces s.phase s.direction hs.2.1 hs.2.2

theorem admitted_frame_atoms (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (i : Fin 3) : IsAtom (stateAtom s hs i) :=
  CompatibleLogic.frameLine_is_atom s.phase s.direction hs.2.1 hs.2.2 i

/-- The very same homogeneous event as in CompactHomogeneousReturn. -/
def eventLinear (s : State compact Index) : CompatibleLogic.Carrier →ₗ[ℂ] CompatibleLogic.Carrier :=
  CompatibleLogic.homogeneousLinear (sharedReturn s.phase s.direction)

theorem event_eq_full_carrier (s : State compact Index) (x : CompatibleLogic.Carrier) :
    toCarrier (eventLinear s x) = (fullCarrier s.phase s.direction).mulVec (toCarrier x) :=
  lift_eq_fullCarrier s.phase s.direction x

/-- Its inverse is the adjoint already proved to invert the actual event. -/
def eventEquiv (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    CompatibleLogic.Carrier ≃ₗ[ℂ] CompatibleLogic.Carrier :=
  { eventLinear s with
    invFun := lift (sharedReturn s.phase s.direction).conjTranspose
    left_inv := lift_inverse _ (sharedReturn_unitary s.phase s.direction hs.2.1 hs.2.2)
    right_inv := by
      intro x
      have h := lift_inverse (sharedReturn s.phase s.direction).conjTranspose
        (by simpa using (mul_eq_one_comm.mp
          (sharedReturn_unitary s.phase s.direction hs.2.1 hs.2.2))) x
      simpa using h }

theorem event_injective (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    Function.Injective (eventLinear s) := (eventEquiv s hs).injective

/-- The actual state fields already give the first-column transport. -/
theorem next_direction (s : State compact Index) :
    (next s).direction = (sharedReturn s.phase s.direction).mulVec s.direction := rfl

/-- Companion transport is derived from uniqueness and det(return)=1. -/
theorem next_companion (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    companion (next s).phase (next s).direction =
      (sharedReturn s.phase s.direction).mulVec (companion s.phase s.direction) := by
  have h := companion_unitary_covariance (sharedReturn s.phase s.direction)
    (sharedReturn_unitary s.phase s.direction hs.2.1 hs.2.2)
    s.phase s.direction hs.2.2
  rw [sharedReturn_det_one s.phase s.direction hs.2.1 hs.2.2, one_mul] at h
  exact h

private theorem lift_tangent (U : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    lift U ![0, v 0, v 1] = ![0, (U.mulVec v) 0, (U.mulVec v) 1] := by
  have hv : (fun i : Fin 2 => (![0, v 0, v 1] : CompatibleLogic.Carrier) i.succ) = v := by
    ext i
    fin_cases i <;> rfl
  simp only [lift, Matrix.cons_val_zero, hv]

private theorem lift_mul (U V : Matrix (Fin 2) (Fin 2) ℂ) (x : CompatibleLogic.Carrier) :
    lift U (lift V x) = lift (U * V) x := by
  have ht : (fun i : Fin 2 => lift V x i.succ) = V.mulVec (fun i : Fin 2 => x i.succ) := by
    ext i
    fin_cases i <;> rfl
  change ![(lift V x) 0, (U.mulVec (fun i => lift V x i.succ)) 0,
      (U.mulVec (fun i => lift V x i.succ)) 1] = _
  rw [ht, Matrix.mulVec_mulVec]
  rfl

/-- The complete actual frame is transported by its own event, not by an
independently supplied frame law. -/
theorem next_frame (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    frame (next s).phase (next s).direction =
      sharedReturn s.phase s.direction * frame s.phase s.direction := by
  have h := CarriedFrameEquivalence.frame_unitary_covariance
    (sharedReturn s.phase s.direction)
    (sharedReturn_unitary s.phase s.direction hs.2.1 hs.2.2)
    s.phase s.direction hs.2.2
  rw [sharedReturn_det_one s.phase s.direction hs.2.1 hs.2.2, one_mul] at h
  exact h

/-- Same-label covariance of all three actual frame vectors to the successor. -/
theorem event_frame_vector (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (i : Fin 3) :
    eventLinear s (stateVector s hs i) = stateVector (next s) (next_admitted hs) i := by
  change lift (sharedReturn s.phase s.direction)
    (lift (frame s.phase s.direction) (CompatibleLogic.axis i)) =
    lift (frame (next s).phase (next s).direction) (CompatibleLogic.axis i)
  rw [lift_mul, next_frame s hs]

/-- The actual event transports every compatible subspace to the successor's
same-label subspace, by mapping the span of the calculated frame vectors. -/
theorem event_context (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (S : Set (Fin 3)) :
    (stateSubspace s hs S).map (eventLinear s) = stateSubspace (next s) (next_admitted hs) S := by
  have hf : (fun i => eventLinear s (stateVector s hs i)) =
      stateVector (next s) (next_admitted hs) := funext (event_frame_vector s hs)
  change (CompatibleLogic.frameSubspace s.phase s.direction hs.2.1 hs.2.2 S).map _ =
    CompatibleLogic.frameSubspace (next s).phase (next s).direction
      (next_admitted hs).2.1 (next_admitted hs).2.2 S
  rw [CompatibleLogic.frameSubspace_eq_span, CompatibleLogic.frameSubspace_eq_span,
    Submodule.map_span, Set.image_image]
  change Submodule.span ℂ ((fun i => eventLinear s (stateVector s hs i)) '' S) =
    Submodule.span ℂ (stateVector (next s) (next_admitted hs) '' S)
  rw [hf]

theorem event_atom (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (i : Fin 3) :
    (stateAtom s hs i).map (eventLinear s) = stateAtom (next s) (next_admitted hs) i := by
  have h := event_context s hs {i}
  simpa only [stateSubspace, CompatibleLogic.frameSubspace_singleton, stateAtom] using h

theorem event_compatible (s : State compact Index) (hs : GluedAdmitted compact Index s)
    {P : Submodule ℂ CompatibleLogic.Carrier} (hP : StateCompatible s hs P) :
    StateCompatible (next s) (next_admitted hs) (P.map (eventLinear s)) := by
  rcases hP with ⟨S, rfl⟩
  exact ⟨S, event_context s hs S⟩

/-- Surjectivity on the actual finite contexts, not just closure of forward images. -/
theorem event_context_surjective (s : State compact Index) (hs : GluedAdmitted compact Index s)
    {Q : Submodule ℂ CompatibleLogic.Carrier} (hQ : StateCompatible (next s) (next_admitted hs) Q) :
    ∃ P : Submodule ℂ CompatibleLogic.Carrier, StateCompatible s hs P ∧ P.map (eventLinear s) = Q := by
  rcases hQ with ⟨S, rfl⟩
  exact ⟨stateSubspace s hs S, ⟨S, rfl⟩, event_context s hs S⟩

/-- Actual intersection and actual span commute with the calculated event. -/
theorem event_meet_join (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (P Q : Submodule ℂ CompatibleLogic.Carrier) :
    (CompatibleLogic.conjunction P Q).map (eventLinear s) =
        CompatibleLogic.conjunction (P.map (eventLinear s)) (Q.map (eventLinear s)) ∧
      (CompatibleLogic.disjunction P Q).map (eventLinear s) =
        CompatibleLogic.disjunction (P.map (eventLinear s)) (Q.map (eventLinear s)) := by
  simp only [CompatibleLogic.conjunction, CompatibleLogic.disjunction_eq_sup]
  exact ⟨Submodule.map_inf _ (event_injective s hs), by rw [Submodule.map_sup]⟩

/-- Truth at a carried atom is unchanged when both proposition and atom follow
the actual event. This makes no assertion about arbitrary-vector OR membership. -/
theorem atom_truth_preserved (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (P : Submodule ℂ CompatibleLogic.Carrier) (i : Fin 3) :
    stateAtom (next s) (next_admitted hs) i ≤ P.map (eventLinear s) ↔ stateAtom s hs i ≤ P := by
  rw [← event_atom s hs i]
  exact Submodule.map_le_map_iff_of_injective (event_injective s hs) _ _

/-- The actual admitted state needs no additional logical/frame-law fields. -/
theorem admitted_atom_truth_tables (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (S T : Set (Fin 3)) (i : Fin 3) :
    (stateAtom s hs i ≤ CompatibleLogic.conjunction (stateSubspace s hs S) (stateSubspace s hs T) ↔
      stateAtom s hs i ≤ stateSubspace s hs S ∧ stateAtom s hs i ≤ stateSubspace s hs T) ∧
    (stateAtom s hs i ≤ CompatibleLogic.disjunction (stateSubspace s hs S) (stateSubspace s hs T) ↔
      stateAtom s hs i ≤ stateSubspace s hs S ∨ stateAtom s hs i ≤ stateSubspace s hs T) ∧
    (stateAtom s hs i ≤ stateSubspace s hs Sᶜ ↔ ¬ stateAtom s hs i ≤ stateSubspace s hs S) := by
  exact ⟨CompatibleLogic.atom_conjunction_iff s.phase s.direction hs.2.1 hs.2.2 _ _ i,
    CompatibleLogic.atom_disjunction_iff s.phase s.direction hs.2.1 hs.2.2 ⟨S, rfl⟩ ⟨T, rfl⟩ i,
    CompatibleLogic.atom_complement_iff s.phase s.direction hs.2.1 hs.2.2 S i⟩


/-- On the original frame the quarter event fixes the denominator vector. -/
theorem event_denominator (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    eventLinear s (stateVector s hs 0) = stateVector s hs 0 := by
  rw [event_frame_vector]
  simp only [stateVector, CompatibleLogic.frameVector_zero]

/-- The actual quarter sends the carried first vector to minus its companion. -/
theorem event_first (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    eventLinear s (stateVector s hs 1) = -stateVector s hs 2 := by
  simp only [stateVector, CompatibleLogic.frameVector_one, CompatibleLogic.frameVector_two]
  change lift _ ![0, s.direction 0, s.direction 1] = _
  rw [lift_tangent, own_direction hs.2.2]
  ext i
  fin_cases i <;> simp

private theorem return_companion (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    (sharedReturn s.phase s.direction).mulVec (companion s.phase s.direction) = s.direction := by
  have hq : sharedReturn s.phase s.direction * sharedReturn s.phase s.direction = -1 :=
    tangentGenerator_square hs.2.1 hs.2.2
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.mulVec s.direction) hq
  change (sharedReturn s.phase s.direction * sharedReturn s.phase s.direction).mulVec s.direction =
    (-1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec s.direction at h
  rw [← Matrix.mulVec_mulVec, own_direction hs.2.2, Matrix.mulVec_neg] at h
  rw [Matrix.neg_mulVec, Matrix.one_mulVec] at h
  exact neg_injective h

/-- The second original tangent vector returns to the first. -/
theorem event_second (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    eventLinear s (stateVector s hs 2) = stateVector s hs 1 := by
  simp only [stateVector, CompatibleLogic.frameVector_one, CompatibleLogic.frameVector_two]
  change lift _ ![0, companion s.phase s.direction 0, companion s.phase s.direction 1] = _
  rw [lift_tangent, return_companion s hs]

/-- Projectively the quarter fixes L and interchanges the two actual frame atoms.
The vector signs remain in event_first/event_second; line logic forgets that sign. -/
theorem original_atom_permutation (s : State compact Index) (hs : GluedAdmitted compact Index s) :
    (stateAtom s hs 0).map (eventLinear s) = stateAtom s hs 0 ∧
    (stateAtom s hs 1).map (eventLinear s) = stateAtom s hs 2 ∧
    (stateAtom s hs 2).map (eventLinear s) = stateAtom s hs 1 := by
  simp only [stateAtom, CompatibleLogic.frameLine, Submodule.map_span, Set.image_singleton]
  change Submodule.span ℂ {eventLinear s (stateVector s hs 0)} =
      Submodule.span ℂ {stateVector s hs 0} ∧
    Submodule.span ℂ {eventLinear s (stateVector s hs 1)} =
      Submodule.span ℂ {stateVector s hs 2} ∧
    Submodule.span ℂ {eventLinear s (stateVector s hs 2)} =
      Submodule.span ℂ {stateVector s hs 1}
  rw [event_denominator, event_first, event_second]
  refine ⟨rfl, ?_, rfl⟩
  apply Submodule.span_singleton_eq_span_singleton.mpr
  exact ⟨(-1 : ℂˣ), by simp⟩


/-- The context is transported by the actual signed isometry already supplied
by the same whole-state return, on either face. -/
theorem event_preserves_actual_pairing (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (x y : CompatibleLogic.Carrier) :
    CompatibleLogic.signedPairing compact (eventLinear s x) (eventLinear s y) =
      CompatibleLogic.signedPairing compact x y := by
  unfold CompatibleLogic.signedPairing
  rw [event_eq_full_carrier, event_eq_full_carrier]
  exact fullCarrier_preservesForm compact s.phase s.direction hs.2.1 hs.2.2
    (toCarrier x) (toCarrier y)

end Concise.CH2LogicTransportDraft
