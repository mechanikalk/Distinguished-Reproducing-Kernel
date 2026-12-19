import BranchExtraction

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

/-- A transition between two tables is another whole-row operation.
    Factoring it through any intermediate table gives the same product.
    In particular the reverse transition is its inverse. -/
theorem branch_edge (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    (∀ R S, SameViews Q R → SameViews Q S → ∃ A, edge R S A ∧
      ∀ B, edge R S B ↔ equal A B) ∧
    (∀ R S T A B, SameViews Q R → edge R S A → edge S T B →
      edge R T (ReadThrough Q A B)) ∧
    (∀ R S A B, SameViews Q R → edge R S A → edge S R B →
      equal (ReadThrough Q A B) Q ∧ equal (ReadThrough Q B A) Q) ∧
    (∀ R T, SameViews Q R → root R T → ∀ A, edge T R A ↔ equal T A) := by
  intro equal root edge
  have only {R S A : X → X → Prop} (r : SameViews Q R) (a : edge R S A)
      (B : X → X → Prop) : edge R S B ↔ equal A B := by
    constructor
    · intro b
      exact branch_cancel_table w ee r a.1 b.1 (fun i j => (a.2 i j).trans (b.2 i j).symm)
    intro ab
    have eq := branch_product_congr (Q:=Q) (show equal R R from fun _ _ => Iff.rfl) ab
    exact ⟨views_congr a.1 ab,fun i j => (eq i j).symm.trans (a.2 i j)⟩
  have join {R S T A B : X → X → Prop} (r : SameViews Q R) (a : edge R S A)
      (b : edge S T B) : edge R T (ReadThrough Q A B) := by
    have eq := branch_product_congr (Q:=Q) a.2 (show equal B B from fun _ _ => Iff.rfl)
    exact ⟨views_product w.1 a.1 b.1,fun i j => (views_associate r a.1 b.1 w.1 i j).symm.trans
      ((eq i j).trans (b.2 i j))⟩
  have loop {R S A B : X → X → Prop} (r : SameViews Q R) (a : edge R S A)
      (b : edge S R B) : equal (ReadThrough Q A B) Q :=
    (only r (join r a b) Q).mp ⟨views_self Q,views_right_unit r⟩
  refine ⟨?_,fun _ _ _ _ _ => join,?_,fun _ _ _ t => only t.1 t⟩
  · intro R S r s
    obtain ⟨A,h,inverse,_⟩ := views_inverse w.1 r
    have eq := branch_product_congr (Q:=Q) inverse (show equal S S from fun _ _ => Iff.rfl)
    have a : edge R S (ReadThrough Q A S) :=
      ⟨views_product w.1 h s,fun i j => (views_associate r h s w.1 i j).symm.trans
        ((eq i j).trans (views_through s (fun _ => Iff.rfl)))⟩
    exact ⟨_,a,only r a⟩
  intro R S A B r a b
  have s := views_congr (views_product w.1 r a.1) a.2
  exact ⟨loop r a b,loop s b a⟩

#print axioms branch_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
