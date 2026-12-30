import BHPrepare
import BHUnder
import BHLink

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

/-- If the target is already the tangent output, its own
    denominator clears both signed roots of the distance. -/
theorem bh_direct (w : rw_marked Q e o f M D P)
    (xr : IntrinsicSum Q x n r) (Br : am_mul Q e o B r A)
    (form : BHForm Q e o q a b A B C)
    (eq : SameRow Q x z) : BHClear Q e o n z b := by
  obtain ⟨ha,hb,_,_,nb,_,aa,bb,_⟩ := form
  refine ⟨hb,nb,?_⟩
  intro s u zs _ uu
  have rs := (an_group w).single ((ag_rows w eq am_refl am_refl).mp xr) zs
  obtain ⟨v,bu,_⟩ := am_total w (cd_axis w hb) u
  have vv := rr_square_product w bb uu bu (am_move w Br am_refl rs am_refl)
  exact ⟨v,bu,bh_whole w ha (rr_square_split w vv aa)⟩

/-- From the target side, either orientation yields a clearing
    count below twice the cleared trace root. -/
theorem bh_upper (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (pt : BJPoint Q e o c x U) (sq : BJTrace Q e o K L i p x)
    (size : BHSize Q e o n q x C) (link : BGLink Q e o n j c x U z Z)
    (twice : IntrinsicSum Q C C t) :
    ∃ d, BHClear Q e o n z d ∧ Smaller Q e o d t := by
  obtain ⟨r,a,b,A,B,y,V,s,m,R,l,h,form,pair,Br,ab,lm,sign⟩ :=
    bh_prepare w kc lc hi hp pn two en curve nn qj Wn pt sq size
  obtain ⟨_,_,_,xr,_,_,_,_,_,_,mr,_⟩ := pair
  obtain ⟨ha,hb,hC,_,_,_,aa,bb,_⟩ := id form
  rcases hs_row_cases w x z with eq|ne
  · have bc := bh_then w (count_square_bound w hb bb) (bh_under w two en form).1
    exact ⟨b,bh_direct w xr Br form eq,bh_up w bc ⟨C,hC,twice⟩⟩
  have hn := rc_succ (count_one w) two
  obtain ⟨v,hv,jB⟩ := cd_mul w (count_mul w hn hn nn) (count_mul w hb hb bb)
  obtain ⟨d,hd,dd⟩ := rc_distance w (count_mul w ha ha aa) hv
  have gap : BHGap Q e o A v d := ⟨hd,dd⟩
  have rm := aq_comm w mr (an_sum_axis w (zr_axis w pt.1) (cd_axis w hn) xr)
  exact ⟨d,bh_link w two nn xr Br form jB gap rm ab lm (bh_whole w hC sign) link ne,
    bh_gap_lt w two en nn form jB gap twice⟩

#print axioms bh_direct
#print axioms bh_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
