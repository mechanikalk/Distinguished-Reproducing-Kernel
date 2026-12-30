import BNMinus
import BNFlip

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f l g h m k F u d a b c x : X}

/-- The displacement m² and form g k² give a square after scaling
    both bases by g. Its count root g²mk supplies the ordinate at −lg. -/
theorem bn_first (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hg : rc_count Q e o g) (hh : rc_count Q e o h)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k)
    (form : BNForm Q e o h l F) (kk : am_mul Q e o k k u)
    (gu : am_mul Q e o g u F) (gh : am_mul Q e o g h d)
    (lg : am_mul Q e o l g a) (mm : am_mul Q e o m m b)
    (lb : IntrinsicSum Q l b h) (cube : hs_cube Q e o d c)
    (ax : IntrinsicSum Q a x o) : ∃ Y, BJPoint Q e o c x Y := by
  have al := cd_axis w hl
  have ah := cd_axis w hh
  have flip := bn_flip w form
  obtain ⟨L,cl,_⟩ := denominator_cube w al
  obtain ⟨H,ch,_⟩ := denominator_cube w ah
  have ab := am_closed w mm (ad_axis w mm)
  obtain ⟨R,bF,_⟩ := am_total w ab F
  have change := bn_change w cl ch lb flip bF
  obtain ⟨G,hG,gg⟩ := cd_mul w hg hg
  obtain ⟨J,hJ,gG⟩ := cd_mul w hg hG
  have cg : hs_cube Q e o g J := ⟨G,gg,gG⟩
  have aj := cd_axis w hJ
  obtain ⟨_,JL,_⟩ := am_total w aj L
  obtain ⟨_,JH,_⟩ := am_total w aj H
  obtain ⟨V,JR,_⟩ := am_total w aj R
  obtain ⟨_,aa,a3⟩ := hs_cube_product w cg cl (aq_comm w lg (cd_axis w hg)) JL
  obtain ⟨_,dd,d3⟩ := hs_cube_product w cg ch gh JH
  obtain ⟨_,sq,con⟩ := cube
  have eq := am_congr w d3 con am_refl (am_congr w dd sq am_refl am_refl)
  have sum := ag_distrib w change JL JR (am_move w JH am_refl am_refl eq)
  obtain ⟨p,hp,mk⟩ := cd_mul w hm hk
  obtain ⟨Y,hy,Gp⟩ := cd_mul w hG hp
  obtain ⟨_,bu,_⟩ := am_total w ab u
  obtain ⟨_,GG,_⟩ := am_total w (cd_axis w hG) G
  have Jg := am_compose w (aq_comm w gG (cd_axis w hG)) gg GG
  have full := am_compose w Jg (packet_commute w bu gu bF) JR
  have yy := rr_square_product w GG (rr_square_product w mm kk mk bu) Gp full
  exact ⟨Y,bn_negs w (count_mul w hl hg lg) hy aa a3 yy sum ax⟩

#print axioms bn_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
