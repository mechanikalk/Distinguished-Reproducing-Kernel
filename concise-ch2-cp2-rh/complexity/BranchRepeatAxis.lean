import BranchRepeatProduct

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

/-- Every table with the original views has a unit-row contact on
    the original axis. Such a contact identifies the whole table
    by branch_identify. -/
theorem branch_repeat_axis (w : rw_marked Q e o f M D P) (ee : Q e e) :
    ∀ R, SameViews Q R → ∃ j, Contact.A Q e j ∧ R e j := by
  intro R r
  obtain ⟨i,h⟩ := (branch_identify w ee r).1
  obtain ⟨_,b,value,_,_,law,_⟩ := branch_level w ee r h
  obtain ⟨j,axis,star,_⟩ := am_star_total w value.1
  exact ⟨j,frame_direction.mpr axis,
    (law e j).mpr (ap_swap w (ap_scalar w axis) (am_star_rev w star))⟩

#print axioms branch_repeat_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
