import BranchSpanProduct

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

/-- A joint comparison can be tested on the two components.
    Each direction is independent of the choice of representatives. -/
theorem branch_span_compare (Q : X → X → Prop) (e o : X) :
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
    ∀ b c a pack left right, rectangle b c a pack left right →
      (∀ U V A B, level b Q U → level c Q V → level b Q A → level c Q B →
        (equal (pack U V) (pack A B) ↔ equal U A ∧ equal V B)) ∧
      ∀ W Z, level a Q W → level a Q Z →
        (equal W Z ↔ equal (left W) (left Z) ∧ equal (right W) (right Z)) := by
  intro equal move stage level rectangle
  intro b c a pack left right law
  constructor
  · intro U V A B u v x y
    have z := law.1 A B x y
    have base := (law.2.2 A B _ x y z).mp (fun _ _ => Iff.rfl)
    refine (law.2.2 U V _ u v z).trans ?_
    exact ⟨fun eq => ⟨fun i j => (eq.1 i j).trans (base.1 i j).symm,
      fun i j => (eq.2 i j).trans (base.2 i j).symm⟩,
      fun eq => ⟨fun i j => (eq.1 i j).trans (base.1 i j),
      fun i j => (eq.2 i j).trans (base.2 i j)⟩⟩
  intro W Z x y
  have l := law.2.1 W x
  have base := (law.2.2 _ _ W l.1 l.2 x).mpr ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  have test := law.2.2 _ _ Z l.1 l.2 y
  exact ⟨fun eq => test.mp (fun i j => (base i j).trans (eq i j)),
    fun eq i j => (base i j).symm.trans (test.mpr eq i j)⟩

#print axioms branch_span_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
