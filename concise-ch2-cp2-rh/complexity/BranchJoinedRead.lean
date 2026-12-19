import BranchJoined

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

/-- At a positive return the matching row is live. Reading the
    same pool on both sides of any probe imposes exactly the same
    constraint as the first match alone. -/
theorem branch_joined_read (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let fits := fun F : (X → X → Prop) → Prop => ∀ U, F U → SameViews Q U
    let joined := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let agree := fun F : (X → X → Prop) → Prop => ∀ U V, F U → F V → equal U V
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    ∀ F, fits F → ∀ S, SameViews Q S → ∀ i j,
      (ReadThrough Q (joined F) S i j ↔
        agree F ∧ ∃ U, F U ∧ ReadThrough Q U S i j) ∧
      (query S i j (joined F) ↔ agree F ∧ ∃ U, F U ∧ query S i j U) := by
  intro equal fits joined agree query F ok S s i j
  have collapse := (branch_joined_views w ee F ok).2.2.2.2
  have same : equal S S := fun _ _ => Iff.rfl
  have forced (z k : X) (row : ∀ t, joined F i t ↔ Q z t) (hit : Q z k) :
      agree F ∧ ∃ U, F U := by
    obtain ⟨U,p,t⟩ := (row k).mpr hit
    have eq (V : X → X → Prop) (q : F V) : equal U V :=
      branch_included_rows w ee U V (ok U p) (ok V q) i k t z
        (fun l h => (row l).mp ⟨U,p,h⟩) (fun l h => (row l).mp ⟨V,q,h⟩)
    refine ⟨?_,U,p⟩
    intro A B a b x y
    exact (eq A a x y).symm.trans (eq B b x y)
  have via (U : X → X → Prop) (p : F U) (a : agree F) :
      query S i j (joined F) ↔ query S i j U := by
    have eq := (collapse U p).mpr a
    exact branch_product_congr eq (branch_product_congr (Q:=Q) same eq) i j
  constructor
  · constructor
    · rintro ⟨z,row,h⟩
      obtain ⟨k,col⟩ := views_row (views_reverse (views_transpose s)) j
      obtain ⟨a,U,p⟩ := forced z k row ((col z).mp h)
      have eq := (collapse U p).mpr a
      exact ⟨a,U,p,z,fun t => (eq i t).symm.trans (row t),h⟩
    rintro ⟨a,U,p,h⟩
    exact (branch_product_congr ((collapse U p).mpr a) same i j).mpr h
  constructor
  · intro h
    obtain ⟨z,row,y,next,V,q,v⟩ := h
    obtain ⟨b,col⟩ := views_row (views_reverse (views_transpose (ok V q))) j
    obtain ⟨k,back⟩ := views_row (views_reverse (views_transpose s)) b
    obtain ⟨a,U,p⟩ := forced z k row ((back z).mp ((next b).mpr ((col y).mp v)))
    exact ⟨a,U,p,(via U p a).mp ⟨z,row,y,next,V,q,v⟩⟩
  rintro ⟨a,U,p,h⟩
  exact (via U p a).mpr h

#print axioms branch_joined_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
