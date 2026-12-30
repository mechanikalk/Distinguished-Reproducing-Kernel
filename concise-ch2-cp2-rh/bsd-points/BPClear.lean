import BPContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q j c x y m b a A R u : X}

/-- Use the same horizontal reading bx = a in the point and contact
    equations. Clearing gives 4(a³ + cb³)(bm²) = (3a²)², including
    the case of a blank multiplier. -/
theorem bp_clear (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (pt : FibrePoint Q e o c x y) (hit : BPContact Q e o m x y)
    (bx : am_mul Q e o b x a) (ra : Aligned Q e a) (rc : Aligned Q e c)
    (aa : am_mul Q e o a a A) (qA : am_mul Q e o q A R) (mm : am_mul Q e o m m u) :
    ∃ h B C D g v, am_mul Q e o a A B ∧ hs_cube Q e o b C ∧ am_mul Q e o c C D ∧
      IntrinsicSum Q B D h ∧ am_mul Q e o j h g ∧ am_mul Q e o b u v ∧
      ∃ t, am_mul Q e o g v t ∧ am_mul Q e o R R t := by
  obtain ⟨_,Y,⟨_,xx,cube⟩,yy,sum⟩ := pt
  obtain ⟨X₂,_,_,_,xx',twice,three,my,ss⟩ := hit
  have rb := ad_axis w bx
  have rj := am_closed w nn (ad_axis w nn)
  have ry := ad_axis w yy
  obtain ⟨C,⟨L,bb,bl⟩,rC⟩ := denominator_cube w rb
  have scaled := aq_quad w bx bx bb xx aa
  obtain ⟨B,aA,_⟩ := am_total w ra A
  have cx := aq_quad w bx scaled bl cube aA
  obtain ⟨D,cd,_⟩ := am_total w rc C
  obtain ⟨h,cy,_⟩ := am_total w rC Y
  have add := ag_distrib w sum cx (aq_comm w cd rC) cy
  obtain ⟨g,jh,_⟩ := am_total w rj h
  obtain ⟨v,bu,_⟩ := am_total w rb u
  refine ⟨h,B,C,D,g,v,aA,⟨L,bb,bl⟩,cd,add,jh,bu,?_⟩
  have grp := an_group w
  obtain ⟨_,qx,_⟩ := am_total w (ad_axis w qA) X₂
  have qz := ad_right w grp (an_swap w en) ((ri_double w two).mpr twice) am_one_left qx
  have qx' := am_move w qx am_refl (am_congr w xx' xx am_refl am_refl) (grp.single qz three)
  have lz := packet_commute w qx' scaled qA
  obtain ⟨T,yu,_⟩ := am_total w (am_closed w yy ry) u
  have square := rr_square_product w yy mm (aq_comm w my ry) yu
  obtain ⟨_,jt,_⟩ := am_total w rj T
  have zz := rr_square_product w nn square ((ri_double w two).mpr ss) jt
  obtain ⟨_,cb,_⟩ := am_total w rC b
  have ll := am_compose w bb bl (aq_comm w cb rb)
  obtain ⟨S,hv,_⟩ := am_total w (am_closed w cy (am_closed w yy ry)) v
  have product := aq_quad w cy bu cb yu hv
  obtain ⟨t,js,_⟩ := am_total w rj S
  exact ⟨t,am_compose w jh hv js,
    rr_square_product w ll zz lz (packet_commute w jt product js)⟩

#print axioms bp_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
