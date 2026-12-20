import BranchRateReturn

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

/-- An indexed family admits a relabeling that preserves and reflects
    agreement exactly at the original binary depth or above it. -/
theorem branch_scale_encode (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    ∀ t n d h b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t h b →
      ∀ T, indexed d T → (injects T b ↔ ¬ ro_less Q e o h n) := by
  intro equal move stage level indexed injects t n d h b two power size T idx
  have hd := (branch_power_cancel w two power).1
  have hb := (branch_power_cancel w two size).1
  have room := branch_index_level w ee t h b two size Q (views_self Q)
  have order := branch_depth_order w t h b n d two size power
  constructor
  · rintro ⟨get,fit,law⟩ lt
    obtain ⟨H,count,used⟩ := branch_distinct_images w d hd T idx get
      (fun A B a v => (law A B a v).mp)
    refine branch_size_mono w d b hd hb H _ count room ?_ (order.mp lt)
    intro U u
    obtain ⟨A,a,eq⟩ := used U u
    exact branch_change Q e o b Q _ U (fit A a) eq
  intro le
  obtain ⟨get,fit,law⟩ := branch_wire_recode w d b hd hb
    (fun lt => le (order.mpr lt)) T _ idx room
  refine ⟨get,?_,fun A B a v =>
    law A B ⟨A,a,fun _ _ => Iff.rfl⟩ ⟨B,v,fun _ _ => Iff.rfl⟩⟩
  intro A a
  obtain ⟨U,u,eq⟩ := fit A ⟨A,a,fun _ _ => Iff.rfl⟩
  exact branch_change Q e o b Q U _ u (fun i j => (eq i j).symm)

#print axioms branch_scale_encode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
