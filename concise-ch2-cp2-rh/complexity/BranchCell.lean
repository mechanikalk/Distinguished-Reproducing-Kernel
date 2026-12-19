import BranchRelative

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

/-- Recover a table from a single proposed positive entry before
    knowing the parent or the depth. Blank pairing is the exact
    obstruction. The one candidate works for all subsequent tests. -/
theorem branch_cell (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ i j, ∃ p, ap_value Q e o i j p ∧
      ((SameRow Q p o ∧ ∀ T, SameViews Q T → ¬ T i j) ∨
       (¬ SameRow Q p o ∧ ∃ a T, am_mul Q e o a p e ∧ SameViews Q T ∧ T i j ∧ move T e a ∧
         (∀ U, SameViews Q U → (U i j ↔ equal T U)) ∧
         ∀ d R, SameViews Q R → ∀ x, move R e x →
           ((∃ U, level d R U ∧ U i j) ↔ rpow_at Q e o a d x))) := by
  intro equal move stage level i j
  obtain ⟨p,ij,_⟩ := ap_total w i j
  refine ⟨p,ij,?_⟩
  rcases ro_cases w p with po|live
  · refine .inl ⟨po,?_⟩
    intro T t cell
    obtain ⟨_,b,h,_,nz,_⟩ := branch_level w ee t cell
    exact nz (am_trans (ap_unique w h ij) po)
  obtain ⟨a,ax,nz,_,_,ap,_⟩ := am_inverse w ij.1 live
  obtain ⟨H,J,pair,unit⟩ := (ra_axis w ax).resolve_left nz
  obtain ⟨T,t,map,_⟩ := views_table w.1 (repeat_paired.mpr pair)
  have ea := map e a unit
  obtain ⟨u,ai,_⟩ := am_total w ax i
  have eu := ((branch_action w ee t ea).2.2 i u).mpr ai
  have cell := (eu j).mpr ((branch_entry w ee u j).mpr (ap_linear w ij ai ap))
  have only := (branch_identify w ee t).2 i j cell
  refine .inr ⟨live,a,T,ap,t,cell,ea,only,?_⟩
  intro d R r x ex
  constructor
  · rintro ⟨U,⟨_,y,ey,s,b,eb,by'⟩,hit⟩
    have ab := (branch_same_scale w t s ea eb).mp ((only U s).mp hit)
    exact rpow_move w by' (am_rev ab) am_refl (fun k => (ey k).symm.trans (ex k))
  exact fun power => ⟨T,⟨r,x,ex,t,a,ea,power⟩,cell⟩

/-- Equality of rows can be tested by the origin of their difference. -/
theorem branch_row_cases (w : rw_marked Q e o f M D P) (x y : X) :
    SameRow Q x y ∨ ¬ SameRow Q x y := by
  obtain ⟨z,yz,_⟩ := (an_group w).inverse y
  obtain ⟨u,xz⟩ := (an_group w).reversible.toProbeSum.total x z
  rcases ro_cases w u with h|h
  · exact .inl ((an_group w).cancel (an_swap w xz) (an_swap w yz) h)
  exact .inr (fun xy => h ((an_group w).single ((ag_rows w xy am_refl am_refl).mp xz) yz))

#print axioms branch_cell
#print axioms branch_row_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
