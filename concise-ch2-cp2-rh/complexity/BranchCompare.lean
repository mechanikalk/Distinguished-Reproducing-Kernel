import BranchLeaf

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

/-- A terminal product returns exactly to the product of its
    ancestors. No comparison order on the ancestors is used. -/
theorem branch_terminal_product (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ d S T U V, level d S U → level d T V → ∀ A,
      level d A (ReadThrough Q U V) ↔ equal (ReadThrough Q S T) A := by
  intro equal move stage level d S T U V
  rintro ⟨s,x,ex,u,a,ea,ax⟩ ⟨t,y,ey,v,b,eb,by'⟩ A
  obtain ⟨c,ba,_⟩ := am_total w (branch_action w ee v eb).1 a
  obtain ⟨z,yx,_⟩ := am_total w (branch_action w ee t ey).1 x
  have cz := (rpow_product w ba by' ax).mpr yx
  have r := views_product w.1 s t
  have ec := branch_product w v ea eb ba
  have ez := branch_product w t ex ey yx
  have out : stage d z (ReadThrough Q U V) := ⟨views_product w.1 u v,c,ec,cz⟩
  constructor
  · intro h
    exact (branch_leaf w ee).2 d _ _ _ _ ⟨r,z,ez,out⟩ h (fun _ _ => Iff.rfl)
  intro eq
  exact ⟨views_congr r eq,z,fun j => (eq e j).symm.trans (ez j),out⟩

/-- Comparing the product of two leaves back at their common parent
    recovers precisely the transition between their first branches. -/
theorem branch_compare (w : rw_marked Q e o f M D P) (ee : Q e e) (d : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    let compare := fun d R U V B =>
      SameViews Q B ∧ level d (ReadThrough Q R B) (ReadThrough Q U V)
    ∀ R S T U V, SameViews Q R → root R S → root R T →
      level d S U → level d T V → ∀ B, compare d R U V B ↔ edge S T B := by
  intro equal move stage level root edge compare R S T U V _ s t a b B
  have lift := branch_terminal_product w ee d S T U V a b (ReadThrough Q R B)
  have step (h : SameViews Q B) (i j : X) :
      ReadThrough Q R B i j ↔ ReadThrough Q S (ReadThrough Q S B) i j :=
    (branch_product_congr (Q:=Q) s.2 (show equal B B from fun _ _ => Iff.rfl) i j).symm.trans
      (views_associate s.1 s.1 h w.1 i j)
  constructor
  · rintro ⟨h,c⟩
    exact ⟨h,branch_cancel_table w ee s.1 (views_product w.1 s.1 h) t.1
      (fun i j => (step h i j).symm.trans (lift.mp c i j).symm)⟩
  rintro ⟨h,c⟩
  have eq := branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl) c
  exact ⟨h,lift.mpr (fun i j => (eq i j).symm.trans (step h i j).symm)⟩

#print axioms branch_terminal_product
#print axioms branch_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
