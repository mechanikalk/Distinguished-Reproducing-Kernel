import HVReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h a b : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U V : (X × (α → X)) × (X × (α → X))}

/-- At a nonzero eigenvalue the input and response have equal mass.
    Testing each slot separately exposes the same mixed reading in
    opposite orientations. -/
theorem hw_balance (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HTEigen Q e o F R h U V) (nh : ¬ SameRow Q h o)
    (left : HTRead Q e o F U.1 U.1 a) (right : HTRead Q e o F U.2 U.2 b) :
    SameRow Q a b := by
  obtain ⟨ru,rv,_⟩ := ht_symmetric w idx ev.1
  obtain ⟨x,vu⟩ := ht_read_total (A:=V.1) (B:=U.1) w idx rv.1 ru.1
  obtain ⟨y,other⟩ := ht_read_total (A:=V.2) (B:=U.2) w idx rv.2 ru.2
  obtain ⟨z,uv⟩ := ht_read_total (A:=U.1) (B:=V.1) w idx ru.1 rv.1
  have pad := ht_pad (A:=(o,U.1.2)) w idx ru am_refl (am_null w)
  have put := ht_pad (A:=(o,U.1.2)) w idx rv am_refl (am_null w)
  have ha := ev.2.2 (U.1,(o,U.1.2)) ⟨ru.1,am_null w⟩ a x (pad.1 _ a left) (put.1 _ x vu)
  have hb := ev.2.2 ((o,U.1.2),U.2) ⟨am_null w,ru.2⟩ b y (pad.2 _ b right) (put.2 _ y other)
  have xx := ac_star_product w (ht_real w idx ev) (ht_read_star w idx left left) ha ha
  have xz := am_star_congr w xx (ht_read_star w idx vu uv) am_refl
  have yz := ev.1.1.2.2 _ _ ev.1.2 y z other uv
  exact (am_cancel w nh ha hb).mpr (am_trans xz (am_rev yz))

#print axioms hw_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
