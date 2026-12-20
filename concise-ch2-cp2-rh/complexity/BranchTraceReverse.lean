import BranchTraceFlip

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

/-- Reversing a live product reverses its factors. -/
theorem branch_trace_reverse (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let flip := fun (A : X → X → Prop) i j => A j i
    ∀ A B, SameViews Q A → SameViews Q B →
      equal (flip (ReadThrough Q A B)) (ReadThrough Q (flip B) (flip A)) := by
  intro equal flip
  intro A B a b i j
  have live (T : X → X → Prop) (v : SameViews Q T) := (branch_transport w ee T v).2.1
  obtain ⟨x,h⟩ := views_row (views_reverse (live B b)) i
  have col : ∀ k, Q k x ↔ B k i := fun k =>
    Iff.trans ⟨w.1 _ _,w.1 _ _⟩ (h k).symm
  exact (views_through_column a col).trans (views_through (live A a) h).symm

#print axioms branch_trace_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
