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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- If g=l+1 and h=l²-l+1 then gh=l³+1. The second point
    is at l times that parameter, with ordinate its square. -/
theorem bn_second (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hd : rc_count Q e o d)
    (me : IntrinsicSum Q m e l) (le : IntrinsicSum Q l e g)
    (ml : am_mul Q e o m l b) (be : IntrinsicSum Q b e h)
    (gh : am_mul Q e o g h d) (cube : hs_cube Q e o d c)
    (ly : am_mul Q e o l d y) (dd : am_mul Q e o d d Y) :
    BJPoint Q e o c y Y := by
  have grp := an_group w
  have al := cd_axis w hl
  obtain ⟨L,ll,_⟩ := am_total w al l
  have bL := ad_right w grp me ml am_one_left ll
  have hm := defect_assoc w be (an_swap w me) bL
  obtain ⟨t,lh,_⟩ := am_total w al h
  obtain ⟨z,lL,_⟩ := am_total w al L
  have tb := ag_distrib w hm lh (aq_comm w ml al) lL
  have th := ad_right w grp le lh am_one_left gh
  have ze := defect_assoc w tb be th
  obtain ⟨_,sq,con⟩ := id cube
  have dc := am_move w con am_refl (am_congr w sq dd am_refl am_refl) am_refl
  obtain ⟨A,zc,_⟩ := am_total w (am_closed w lL (am_closed w ll al)) c
  obtain ⟨B,YY,_⟩ := am_total w (am_closed w dd (cd_axis w hd)) Y
  have sum := ad_right w grp ze zc am_one_left (bhc_assoc w dd dc YY)
  exact ⟨zr_whole w (.inl (count_mul w hl hd ly)),zr_whole w (.inl (count_mul w hd hd dd)),
    A,B,hs_cube_product w ⟨L,ll,lL⟩ cube ly zc,YY,sum⟩

#print axioms bn_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
