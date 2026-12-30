import BRReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y g A B T R : X}

/-- The sum of x(x + y) and y² is defined even at coincident rows. -/
def BNForm (Q : X → X → Prop) (e o x y T : X) : Prop :=
  ∃ h k l, IntrinsicSum Q x y h ∧ am_mul Q e o x h k ∧ am_mul Q e o y y l ∧
    IntrinsicSum Q k l T

theorem bn_form (w : rw_marked Q e o f M D P)
    (ax : Aligned Q e x) (ay : Aligned Q e y) : ∃ T, BNForm Q e o x y T := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,xy⟩ := plus x y
  obtain ⟨k,xh,_⟩ := am_total w ax h
  obtain ⟨l,yy,_⟩ := am_total w ay y
  obtain ⟨T,kl⟩ := plus k l
  exact ⟨T,h,k,l,xy,xh,yy,kl⟩

/-- Multiplying the form by the displacement gives the exact
    change of the cube, without cancelling that displacement. -/
theorem bn_change (w : rw_marked Q e o f M D P)
    (xx : hs_cube Q e o x A) (yy : hs_cube Q e o y B)
    (gap : IntrinsicSum Q x g y) (form : BNForm Q e o x y T)
    (gt : am_mul Q e o g T R) : IntrinsicSum Q A R B := by
  obtain ⟨_,x2,x3⟩ := xx
  obtain ⟨_,y2,y3⟩ := yy
  obtain ⟨h,k,l,xy,xh,yl,kl⟩ := form
  have yB := am_move w y3 am_refl (am_congr w y2 yl am_refl am_refl) am_refl
  have ag := ad_axis w gt
  obtain ⟨_,gh,_⟩ := am_total w ag h
  obtain ⟨_,gk,_⟩ := am_total w ag k
  obtain ⟨_,gl,_⟩ := am_total w ag l
  obtain ⟨_,xl,_⟩ := am_total w (ad_axis w x2) l
  have step := bp_square_gap w x2 yl xy gap gh
  exact az_rotate w (ag_distrib w step x3 (packet_commute w gh xh gk) xl)
    (ag_distrib w kl gk gl gt) (ad_right w (an_group w) gap xl gl yB)

#print axioms BNForm
#print axioms bn_form
#print axioms bn_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
