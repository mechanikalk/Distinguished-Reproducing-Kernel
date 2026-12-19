import BranchWireTransfer

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The unit level realizes the capacity of every indexed signal
    family that fits in its interval. No preferred presentation of
    the original record is required. -/
theorem branch_wire_size (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let sends := fun d R (S : ((X → X → Prop) → Prop)) W =>
      ∃ Y : (((X → X → Prop) → Prop) → X → X → Prop), (∀ F, binary d R F → represented S (Y F)) ∧
        derives d R Y W
    let fitsSize := fun d R k W => ∃ S, indexed k S ∧ sends d R S W
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let recordsAt := fun d R b W => ∃ Y, fits d R b Y ∧ derives d R Y W
    ∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b → ∀ d R W,
      (recordsAt d R b W ↔ fitsSize d R b W) ∧
      (fitsSize d R b W ↔ ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ fitsSize d R k W) := by
  intro equal move stage level stable binary indexed derives represented sends fitsSize fits
  intro recordsAt
  intro t h b two power d R W
  have hb := (branch_power_cancel w two power).1
  have size := branch_index_level w ee t h b two power Q (views_self Q)
  have use (k : X) (hk : rc_count Q e o k) (le : ¬ ro_less Q e o b k)
      (via : fitsSize d R k W) : recordsAt d R b W := by
    obtain ⟨Y,fit,read⟩ := branch_wire_transfer w d R k b hk hb le W via _ size
    refine ⟨Y,?_,read⟩
    intro F f
    obtain ⟨U,u,eq⟩ := fit F f
    exact branch_change Q e o b Q _ _ u (fun i j => (eq i j).symm)
  have same := (branch_bounds w b hb).2.1.2
  have send : recordsAt d R b W → fitsSize d R b W := by
    rintro ⟨Y,bound,read⟩
    exact ⟨_,size,Y,fun F f => ⟨Y F,bound F f,fun _ _ => Iff.rfl⟩,read⟩
  refine ⟨⟨send,use b hb same⟩,⟨fun z => ⟨b,hb,same,z⟩,?_⟩⟩
  rintro ⟨k,hk,le,via⟩
  exact send (use k hk le via)

#print axioms branch_wire_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
