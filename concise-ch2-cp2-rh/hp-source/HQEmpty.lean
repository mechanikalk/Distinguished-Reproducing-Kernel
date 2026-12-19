import HQRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c : X}

/-- With no edges both readings retain their original rows. -/
def HQIdle (Q : X → X → Prop) (x h y j : X) : Prop :=
  SameRow Q x y ∧ SameRow Q h j

/-- The initial columns already give the source reading of the empty order. -/
theorem hq_empty (w : rw_marked Q e o f M D P) :
    HQRead Q e o (HQIdle Q) e c ↔ Diagonal Q e o e c := by
  constructor
  · rintro ⟨y,j,⟨x,h,r,⟨_,eh⟩,rc,_,rj⟩,_,s,es,sj⟩
    have se := am_star_congr w es am_star_one am_refl
    exact ⟨r,(ag_rows w (am_rev rj) se am_refl).mp (an_swap w sj),
      (ag_rows w am_refl am_refl (am_rev eh)).mp (an_swap w rc)⟩
  rintro ⟨r,re,cr⟩
  exact ⟨o,r,⟨o,e,r,⟨am_refl,am_refl⟩,an_swap w cr,am_refl,am_refl⟩,
    am_refl,e,am_star_one,an_swap w re⟩

#print axioms HQIdle
#print axioms hq_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
