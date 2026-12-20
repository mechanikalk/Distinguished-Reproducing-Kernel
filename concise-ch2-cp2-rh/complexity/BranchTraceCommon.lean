import BranchRepeatReturn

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

/-- Every table on a level and its transpose give the same positive
    diagonal product. One contact on the unit axis identifies this
    product, which is the unit exactly when the base product is. -/
theorem branch_trace_common (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∃ H j, pos H ∧ Contact.A Q e j ∧ H e j ∧
        (∀ A, level d R A → equal (diag A) H ∧ equal (diag (flip A)) H) ∧
        (equal H Q ↔ equal (diag R) Q) := by
  intro equal move stage level flip diag pos t n d two power R r
  obtain ⟨I,full,onto,_⟩ := branch_index_level w ee t n d two power R r
  obtain ⟨hd,nz,_⟩ := branch_count w two power
  have od := (roc_gap w (rc_null am_refl) hd).mpr
    ⟨d,hd,nz,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  obtain ⟨B,b⟩ := full o (rc_null am_refl) od
  have v := (onto B).mpr ⟨o,b⟩
  have law := (branch_diagonal_product w ee).1
  have positive := law.1 B (branch_last Q e o d R B v)
  obtain ⟨j,axis,hit⟩ := branch_repeat_axis w ee (diag B) positive.1
  have compare := branch_edge_depth w ee diag law t n d two power R R
  refine ⟨diag B,j,positive,axis,hit,?_,(compare B B v v).2.1.symm⟩
  intro A a
  have same := (compare A B a v).1.mp (fun _ _ => Iff.rfl)
  have rev := (branch_transport w ee A (branch_last Q e o d R A a)).2.2.1
  exact ⟨same,fun i k => (rev i k).symm.trans (same i k)⟩

#print axioms branch_trace_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
