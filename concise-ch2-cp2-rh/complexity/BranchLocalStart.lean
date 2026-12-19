import BranchLocalStore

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

/-- Every reading determined by a single parent is covered by a
    record of that parent, which is itself available at the outset. -/
theorem branch_local_start (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
    let records := fun d R b => ∀ H, binary d R H → ∃ V, stored d R b H V
    let covers := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) (S T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∀ M, S M → ∃ H V, stored d R b H V ∧ T V ∧
        ∀ F G, C F → C G → equal (V F) (V G) → equal (M F) (M G)
    ∀ d R b, records d R b → covers d R b (binary d R) (initial d R) (initial d R) := by
  intro equal move stage level stable binary fixedAt initial fits tracks stored records covers
  intro d R b save M m
  obtain ⟨A,a,fixed⟩ := m
  obtain ⟨V,data⟩ := save _ (branch_table_test w ee d R A a)
  have exactAt := data.2.2
  refine ⟨_,V,data,⟨A,a,?_⟩,?_⟩
  · intro F G f g same
    refine (exactAt F G f g).mpr ?_
    intro U _ eq
    exact (f.1 A U eq).symm.trans (same.trans (g.1 A U eq))
  intro F G f g eq
  exact fixed F G f g ((exactAt F G f g).mp eq A a (fun _ _ => Iff.rfl))

#print axioms branch_local_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
