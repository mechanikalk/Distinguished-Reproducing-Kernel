import BHRatio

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

/-- Clear the original displacement, then read its square. -/
theorem bh_trace (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n q) (ed : IntrinsicSum Q e d x) (xr : IntrinsicSum Q x n r)
    (dd : am_mul Q e o d d z) (qz : IntrinsicSum Q q z t)
    (Br : am_mul Q e o B r A) (qB : am_mul Q e o q B F)
    (FU : IntrinsicSum Q F U A) (UU : am_mul Q e o U U V)
    (BB : am_mul Q e o B B R) (qR : am_mul Q e o q R T) (VT : IntrinsicSum Q V T H) :
    am_mul Q e o R t H := by
  have grp := an_group w
  have rB := ad_axis w Br
  have rR := am_closed w BB rB
  obtain ⟨_,Bd,_⟩ := am_total w rB d
  have qd := defect_assoc w (an_swap w en) ed (an_swap w xr)
  have diff := ag_distrib w qd (aq_comm w qB rB) Bd Br
  have BU := am_move w Bd am_refl am_refl (grp.cancel diff FU am_refl)
  have Rz := aq_quad w BU BU BB dd UU
  obtain ⟨_,Rt,_⟩ := am_total w rR t
  exact am_move w Rt am_refl am_refl
    (grp.single (ag_distrib w (an_swap w qz) Rz (aq_comm w qR rR) Rt) VT)

/-- Either orientation of the anchor chord gives the same count. -/
theorem bh_slope (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (form : BHForm Q e o q a b A B C)
    (pair : BGPair Q e o n c W k x Y y Z r s m S)
    (Br : am_mul Q e o B r A) (ab : am_mul Q e o a b l) (lm : am_mul Q e o l m h)
    (sq : BJTrace Q e o K L i p x) :
    SameRow Q h C ∨ IntrinsicSum Q h C o := by
  obtain ⟨t,read,_⟩ := sq
  obtain ⟨pt,_,_,xr,_,nr,_,_,_,mm,mr,_⟩ := pair
  have rt := bm_slope w kc lc hi hp pn en curve pt xr nr mr mm read
  obtain ⟨_,_,_,_,_,_,aa,bb,F,U,V,R,T,H,qB,FU,UU,BB,qR,VT,CC⟩ := form
  obtain ⟨d,ed,probe⟩ := read
  obtain ⟨_,dd,_⟩ := am_total w (az_diff_axis w am_unit (zr_axis w pt.1) ed) d
  have Rt := bh_trace w en ed xr dd ((hj_trace w kc lc hi hp pn dd en).mp probe)
    Br qB FU UU BB qR VT
  obtain ⟨_,ll,_⟩ := am_total w (ad_axis w lm) l
  have AB := aq_quad w ab ab aa bb ll
  obtain ⟨v,rs,_⟩ := am_total w (ad_axis w Br) t
  have At := am_compose w Br rt rs
  obtain ⟨_,Bt,_⟩ := am_total w (ad_axis w Br) v
  have prod := am_compose w (aq_comm w AB (ad_axis w Br)) At
    (am_move w Bt am_refl am_refl (am_rev (am_assoc w BB rs Rt Bt)))
  exact rr_square_split w (aq_quad w ll mm lm lm prod) CC

#print axioms bh_trace
#print axioms bh_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
