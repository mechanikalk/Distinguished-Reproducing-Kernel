import BranchTraceNamed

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

/-- The two products across the four inputs remain equal
    after another product or an exchange of views. -/
theorem branch_trace_join (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let flip := fun (A : X → X → Prop) i j => A j i
    let duo := fun A B U => point A U ∨ point B U
    let acrossPair := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      SameViews Q (W off) ∧
      equal (ReadThrough Q (W (point A)) (W (point B)))
        (ReadThrough Q (W off) (W (duo A B)))
    let threeLive := fun A B (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      SameViews Q (W (point A)) ∧ SameViews Q (W (point B)) ∧ SameViews Q (W (duo A B))
    ∀ A B W, threeLive A B W → acrossPair A B W →
      acrossPair A B (fun F => flip (W F)) ∧
      ∀ Y, threeLive A B Y → acrossPair A B Y →
        acrossPair A B (fun F => ReadThrough Q (W F) (Y F)) := by
  intro equal off point flip duo acrossPair threeLive
  intro A B W live h
  obtain ⟨a,b,c⟩ := live
  obtain ⟨s,first⟩ := h
  constructor
  · refine ⟨(branch_transport w ee _ s).2.1,?_⟩
    have rev (U V : X → X → Prop) (u : SameViews Q U) (v : SameViews Q V) :
        equal (ReadThrough Q (flip U) (flip V)) (flip (ReadThrough Q U V)) :=
      fun i j => (branch_trace_reverse w ee V U v u i j).symm.trans (branch_commute w ee v u j i)
    exact fun i j => (rev _ _ a b i j).trans ((first j i).trans (rev _ _ s c i j).symm)
  rintro Y ⟨u,v,z⟩ ⟨r,second⟩
  refine ⟨views_product w.1 s r,?_⟩
  have merge := branch_product_congr (Q:=Q) first second
  exact fun i j => (branch_four w ee _ _ _ _ a u b v i j).trans
    ((merge i j).trans (branch_four w ee _ _ _ _ s r c z i j).symm)

#print axioms branch_trace_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
