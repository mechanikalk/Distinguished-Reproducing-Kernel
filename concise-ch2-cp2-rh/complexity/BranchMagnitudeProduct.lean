import BranchMagnitude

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

variable {A B : X → X → Prop}

/-- Pointwise agreement on both inputs gives agreement on the full
    product, including every intermediate name. -/
theorem branch_product_congr
    (r : ∀ i j, R i j ↔ A i j) (s : ∀ i j, S i j ↔ B i j) :
    ∀ i j, ReadThrough Q R S i j ↔ ReadThrough Q A B i j := by
  intro i j
  constructor
  · rintro ⟨x,eq,h⟩
    exact ⟨x,fun t => (r i t).symm.trans (eq t),(s x j).mp h⟩
  rintro ⟨x,eq,h⟩
  exact ⟨x,fun t => (r i t).trans (eq t),(s x j).mpr h⟩

/-- Magnitudes multiply under the original operation. Two magnitudes
    agree exactly when the full transport tables agree. -/
theorem branch_magnitude_product (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    let magnitude := fun A i j => ∃ B, root A B ∧ diag B i j
    respects magnitude ∧
    (∀ R S, SameViews Q R → SameViews Q S →
      (equal (magnitude R) (magnitude S) ↔ equal (diag R) (diag S))) ∧
    ∀ R, SameViews Q R → equal (magnitude R) (magnitude (flip R)) := by
  intro equal flip diag pos root respects magnitude
  have mag := branch_magnitude w ee supply
  have law := (branch_diagonal_product w ee).1
  have comp (R S : X → X → Prop) (r : SameViews Q R) (s : SameViews Q S) :
      equal (magnitude R) (magnitude S) ↔ equal (diag R) (diag S) := by
    obtain ⟨p,a,_⟩ := mag R r
    obtain ⟨q,b,_⟩ := mag S s
    refine ⟨fun h i j => (a.2 i j).symm.trans
      ((branch_product_congr (Q:=Q) h h i j).trans (b.2 i j)),?_⟩
    intro h
    exact branch_positive_cancel w ee p.1 q.1 p.2 q.2
      (fun i j => (a.2 i j).trans ((h i j).trans (b.2 i j).symm))
  refine ⟨⟨fun _ r => (mag _ r).1,fun R S r s h =>
    (comp R S r s).mpr (law.2.1 R S r s h),?_⟩,comp,?_⟩
  · intro R S r s
    obtain ⟨p,a,_⟩ := mag R r
    obtain ⟨q,b,_⟩ := mag S s
    have rs := views_product w.1 r s
    have ab := views_product w.1 p.1 q.1
    have eq := branch_product_square w ee (law.1 _ r).1 (law.1 _ s).1 p.1 q.1 a.2 b.2
    have rt : root (diag (ReadThrough Q R S)) (ReadThrough Q (magnitude R) (magnitude S)) :=
      ⟨ab,fun i j => (eq i j).trans (law.2.2 R S r s i j)⟩
    have h := (branch_positive_product w ee p.1 q.1 p.2 q.2).2
    have only := ((mag _ rs).2.2.2.1 _ rt).mp h
    exact fun i j => (only i j).symm
  intro R r
  obtain ⟨_,f,t,_⟩ := branch_transport w ee R r
  exact (comp R _ r f).mpr t

#print axioms branch_product_congr
#print axioms branch_magnitude_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
