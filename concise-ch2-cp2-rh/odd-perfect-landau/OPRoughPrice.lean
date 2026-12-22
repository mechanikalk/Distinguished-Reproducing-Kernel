import OPRoughBlock

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- The variable common multiple c is used twice, first in
    R = (F m) T and then in S = RF, with F = a c. Thus for
    c ≤ Y the scan exponent B S is at most C (Y² T), where
    C = B ((a m) a) is fixed before c and T. -/
theorem op_rough_price {B C F H R S T U V W Y : X} (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (am : am_mul Q e o a m H) (ha' : am_mul Q e o H a u) (bu : am_mul Q e o B u C)
    (hc : rc_count Q e o c) (hY : rc_count Q e o Y) (cy : Within Q e o c Y)
    (ac : am_mul Q e o a c F) (fm : am_mul Q e o F m h) (wt : am_mul Q e o h T R)
    (rf : am_mul Q e o R F S) (bs : am_mul Q e o B S x)
    (hT : rc_count Q e o T) (yy : am_mul Q e o Y Y U)
    (ut : am_mul Q e o U T V) (cv : am_mul Q e o C V W) :
    Within Q e o x W := by
  have hc' := aq_quad w ac (am_one_right w (cd_axis w hm)) am (am_one_right w (cd_axis w hc)) fm
  obtain ⟨z,hz,ct⟩ := cd_mul w hc hT
  have hz' := op_reassociate w hc' ct wt
  obtain ⟨j,_,zc⟩ := cd_mul w hz hc
  have uj := aq_quad w hz' ac ha' zc rf
  have cj := am_compose w bu uj bs
  obtain ⟨v,_,cc⟩ := cd_mul w hc hc
  have vt := aq_quad w ct (am_one_right w (cd_axis w hc)) cc (am_one_right w (cd_axis w hT)) zc
  have jv := op_within_mul w hT (op_double_band_square w hc hY cy cc yy)
    (aq_comm w vt (cd_axis w hT)) (aq_comm w ut (cd_axis w hT))
  exact op_within_mul w (count_mul w hB (count_mul w (count_mul w ha hm am) ha ha') bu) jv cj cv

#print axioms op_rough_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
