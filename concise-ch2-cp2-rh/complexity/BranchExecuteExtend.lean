import BranchExecuteDecode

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

/-- Extend a reading on the rectangle to all pairs of table names.
    The extension respects agreement in both arguments and recovers
    the prescribed reading on every eligible pair. -/
theorem branch_execute_extend (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let rectangle := fun b c a
        (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
        (left right : (X → X → Prop) → X → X → Prop) =>
      (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
      (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
      ∀ U V W, level b Q U → level c Q V → level a Q W →
        (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let respects := fun (H : (X → X → Prop) → (X → X → Prop) → X → X → Prop) =>
      ∀ A B U V, equal A B → equal U V → equal (H A U) (H B V)
    ∀ b c a pack left right, rectangle b c a pack left right →
      ∀ get, coherent get → ∃ H, respects H ∧
        ∀ A B, level b Q A → level c Q B → equal (H A B) (get (pack A B)) := by
  intro equal move stage level rectangle coherent respects
  intro b c a pack left right law get keep
  have compare := (branch_span_compare Q e o b c a pack left right law).1
  let H := fun A B i j => ∃ U V, level b Q U ∧ level c Q V ∧
    equal A U ∧ equal B V ∧ get (pack U V) i j
  refine ⟨H,?_,?_⟩
  · intro A B U V ab uv i j
    constructor
    · rintro ⟨T,W,t,z,at',uw,hit⟩
      exact ⟨T,W,t,z,fun x y => (ab x y).symm.trans (at' x y),
        fun x y => (uv x y).symm.trans (uw x y),hit⟩
    rintro ⟨T,W,t,z,bt,vw,hit⟩
    exact ⟨T,W,t,z,fun x y => (ab x y).trans (bt x y),
      fun x y => (uv x y).trans (vw x y),hit⟩
  intro A B x y i j
  refine ⟨?_,fun hit => ⟨A,B,x,y,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,hit⟩⟩
  rintro ⟨U,V,u,v,au,bv,hit⟩
  have same := (compare A B U V x y u v).mpr ⟨au,bv⟩
  exact (keep _ _ same i j).mpr hit

#print axioms branch_execute_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
