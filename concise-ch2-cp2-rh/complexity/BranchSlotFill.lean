import BranchSlotPull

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

/-- Fill every unused slot with one eligible candidate. The resulting
    map respects agreement on all table names and keeps the original
    reading at every slot reached by a binary input. -/
theorem branch_slot_fill (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    ∀ d R m S b, resolves d R → (∃ A, level m S A) →
      ∀ Y, visible d R Y → fits d R b Y → ∀ get, coherent get →
        (∀ F, binary d R F → level m S (get (Y F))) →
        ∃ H, coherent H ∧ (∀ T, level b Q T → level m S (H T)) ∧
          ∀ F, binary d R F → equal (H (Y F)) (get (Y F)) := by
  intro equal move stage level stable binary fits sameOn visible coherent clear resolves
  rintro d R m S b resolve ⟨A,a⟩ Y seen bound get keep valid
  let used := fun T => ∃ F, binary d R F ∧ equal T (Y F)
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  let H := fun T => choose (used T) (get T) A
  have gate (T : X → X → Prop) := branch_gate X (used T) (used T) (get T) A (get T) A
  refine ⟨H,?_,?_,fun F f => (gate (Y F)).1 ⟨F,f,fun _ _ => Iff.rfl⟩⟩
  · intro T U eq
    have same : used T ↔ used U := by
      constructor
      · rintro ⟨F,f,t⟩
        exact ⟨F,f,fun i j => (eq i j).symm.trans (t i j)⟩
      rintro ⟨F,f,u⟩
      exact ⟨F,f,fun i j => (eq i j).trans (u i j)⟩
    exact (branch_gate X (used T) (used U) (get T) A (get U) A).2.2
      same (keep T U eq) (fun _ _ => Iff.rfl)
  intro T t
  have pin := branch_table_test w ee b Q T t
  have test : clear d R (fun F => equal T (Y F)) :=
    ⟨fun F f => pin.2 _ (bound F f),
      fun F G f g same => pin.1 _ _ (seen F G f g same)⟩
  rcases resolve _ test with hit|empty
  · have agree := (gate T).1 hit
    obtain ⟨F,f,eq⟩ := hit
    exact branch_change Q e o m S _ (H T) (valid F f)
      (fun i j => (keep T (Y F) eq i j).symm.trans (agree i j).symm)
  exact branch_change Q e o m S A (H T) a (fun i j => ((gate T).2.1 empty i j).symm)

#print axioms branch_slot_fill
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
