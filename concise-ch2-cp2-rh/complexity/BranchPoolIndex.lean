import BranchPoolChildren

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

/-- Every parent can be read at a unit entry in
    either presentation. The lower pair may be taken from
    either root without affecting the answer. -/
theorem branch_pool_index (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ R A, level d R A →
      (∃ j, Contact.A Q e j ∧ ∀ F, binary d R F → (raw d R F e j ↔ F A)) ∧
      ∀ U, root A U → ∃ j, Contact.A Q e j ∧
        ∀ F, binary d R F → (bothChildren m R F e j ↔ F A) := by
  intro equal move stage level stable binary root raw siblings bothChildren
  intro d m hd step R A a
  have cell (b : X) (U : X → X → Prop) (u : level b R U) :
      ∃ j, Contact.A Q e j ∧ ∀ F, stable F → (raw b R F e j ↔ F U) := by
    have v := branch_last Q e o b R U u
    obtain ⟨j,axis,hit⟩ := branch_repeat_axis w ee U v
    refine ⟨j,axis,?_⟩
    intro F f
    refine ⟨?_,fun p => ⟨U,u,p,hit⟩⟩
    rintro ⟨B,b',p,q⟩
    exact (f U B (((branch_identify w ee v).2 e j hit B (branch_last Q e o b R B b')).mp q)).mpr p
  obtain ⟨j,axis,hit⟩ := cell d A a
  refine ⟨⟨j,axis,fun F f => hit F f.1⟩,?_⟩
  intro U u
  have here := (branch_project w d m hd step R U).mpr
    ⟨u.1,branch_change Q e o d R A _ a (fun i k => (u.2 i k).symm)⟩
  obtain ⟨k,axis',read⟩ := cell m U here
  refine ⟨k,axis',?_⟩
  intro F f
  exact (read (siblings F) (fun V W eq => f.1 _ _ (branch_product_congr (Q:=Q) eq eq))).trans
    (f.1 _ A u.2)

#print axioms branch_pool_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
