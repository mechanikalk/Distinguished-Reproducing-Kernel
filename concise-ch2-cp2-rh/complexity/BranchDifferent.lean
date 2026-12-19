import BranchReverseScale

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

/-- The magnitude is genuinely nonconstant. The doubled unit gives
    a pair of opposite transitions with distinct readings. -/
theorem branch_different (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let magnitude := fun A i j => ∃ B, root A B ∧ diag B i j
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∃ t R A B, IntrinsicSum Q e e t ∧ move R e t ∧ pos R ∧
      edge Q R A ∧ edge R Q B ∧ equal (magnitude R) R ∧
      ¬ equal R Q ∧ ¬ equal (magnitude A) (magnitude B) := by
  intro equal move flip diag pos root magnitude edge
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have live : ¬ SameRow Q t o := fun z => an_not_two w ((ag_rows w am_refl am_refl z).mp two)
  have ht : ro_positive Q e o t := ⟨ro_add w (ro_unit w).1 (ro_unit w).1 two,live⟩
  obtain ⟨R,r,h,et⟩ := ((branch_interface w ee).1 t).mp ht
  have neq : ¬ equal R Q := by
    intro eq
    have te : SameRow Q t e := fun i => (et i).symm.trans (eq e i)
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
    exact am_one_live w ((an_group w).cancel two zero te)
  have law := (branch_magnitude_product w ee supply).1
  have fixed := ((branch_magnitude w ee supply R r).2.2.2.2).mp h
  obtain ⟨A,a,_⟩ := (branch_edge w ee).1 Q R (views_self Q) r
  obtain ⟨B,b,_⟩ := (branch_edge w ee).1 R Q r (views_self Q)
  refine ⟨t,R,A,B,two,et,⟨r,h⟩,a,b,fixed,neq,?_⟩
  intro same
  have eq := (branch_reverse_scale w ee magnitude law Q R A B (views_self Q) a b).2.mp same
  exact neq (fun i j => (fixed i j).symm.trans
    ((eq i j).symm.trans (branch_read_unit w ee magnitude law i j)))

#print axioms branch_different
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
