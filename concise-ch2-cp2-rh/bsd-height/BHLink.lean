import BHLIntercept
import BHLSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {A B C F G H K L R S T U V W Z : X}

/-- On either chord through (2,4), the count gap between A and 4B
    clears every signed root of the third distance. -/
theorem bh_link (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j)
    (xr : IntrinsicSum Q x n r) (Br : am_mul Q e o B r A)
    (form : BHForm Q e o q a b A B C) (jB : am_mul Q e o j B v)
    (gap : BHGap Q e o A v d) (rm : am_mul Q e o r m U)
    (ab : am_mul Q e o a b h) (hm : am_mul Q e o h m l) (hl : Whole Q e o l)
    (link : BGLink Q e o n j c x U z Z) (ne : ¬ SameRow Q x z) :
    BHClear Q e o n z d := by
  obtain ⟨ha,hb,_,na,nb,_,aa,bb,_⟩ := form
  obtain ⟨nx,_,_,_,L,p,_,rp,first,last,_,third⟩ := link.resolve_left ne
  have nj := (ri_double w two).mp nn
  have nB := aq_live w bb nb nb
  obtain ⟨nd,s,S,vs,ss,dd⟩ := bhl_gap w nj xr nx nB Br jB gap
  obtain ⟨K,jA,_⟩ := am_total w (ad_axis w jB) A
  obtain ⟨k,nk,_⟩ := am_total w (ad_axis w nn) a
  have kk := rr_square_product w nn aa nk jA
  have live := aq_live w nk (ri_two_live w two) na
  have nK := aq_live w kk live live
  obtain ⟨y,my⟩ := (an_group w).reversible.onto m e
  obtain ⟨H,sp,_⟩ := am_total w (ad_axis w ss) p
  have Ky := bhl_intercept w nj xr Br jB rm jA first last vs my sp
  obtain ⟨R,bH,_⟩ := am_total w (ad_axis w bb) H
  obtain ⟨G,hG,kG⟩ := bhl_whole w two nn ha hb aa jA ab hm hl my Ky nk bH
  obtain ⟨F,jr,_⟩ := am_total w (ad_axis w jB) r
  have BF := packet_commute w jr Br jA
  obtain ⟨W,pp,_⟩ := am_total w (zr_axis w rp) p
  obtain ⟨_,BW,_⟩ := am_total w (ad_axis w Br) W
  refine ⟨gap.1,nd,?_⟩
  intro T u zT _ uu
  have FT := (third.2.1 j r T F W nj xr zT jr).mpr pp
  exact bhl_square w nK kk bb (am_compose w BF FT BW) BW pp ss dd sp bH hG kG uu

#print axioms bh_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
