import BranchEdge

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

/-- Every composition-preserving positive reading measures the same
    factorization of the transition. The readings in the two directions
    are reciprocal, and agreement at both endpoints fixes the factor. -/
theorem branch_edge_measure (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∀ F, respects F →
      (∀ R S A, SameViews Q R → edge R S A → edge (F R) (F S) (F A)) ∧
      (∀ R S U V A B, SameViews Q R → SameViews Q U → edge R S A → edge U V B →
        equal (F R) (F U) → (equal (F S) (F V) ↔ equal (F A) (F B))) ∧
      (∀ R S A B, SameViews Q R → edge R S A → edge S R B →
        equal (ReadThrough Q (F A) (F B)) Q ∧ equal (ReadThrough Q (F B) (F A)) Q) := by
  intro equal pos respects edge F law
  have go {R S A : X → X → Prop} (r : SameViews Q R) (a : edge R S A) :
      edge (F R) (F S) (F A) := by
    have pr := views_product w.1 r a.1
    have eq := law.2.1 _ S pr (views_congr pr a.2) a.2
    exact ⟨(law.1 A a.1).1,fun i j => (law.2.2 R A r a.1 i j).trans (eq i j)⟩
  refine ⟨fun _ _ _ => go,?_,?_⟩
  · intro R S U V A B r u a b same
    obtain ⟨p,ps⟩ := go r a
    obtain ⟨q,qv⟩ := go u b
    have id : equal (F B) (F B) := fun _ _ => Iff.rfl
    have rv := branch_product_congr (Q:=Q) same id
    constructor
    · intro sv
      exact branch_cancel_table w ee (law.1 R r).1 p q (fun i j =>
        (ps i j).trans ((sv i j).trans ((rv i j).trans (qv i j)).symm))
    intro ab i j
    exact (ps i j).symm.trans ((branch_product_congr (Q:=Q) same ab i j).trans (qv i j))
  intro R S A B r a b
  have s := views_congr (views_product w.1 r a.1) a.2
  exact (branch_edge w ee).2.2.1 _ _ _ _ (law.1 R r).1 (go r a) (go s b)

#print axioms branch_edge_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
