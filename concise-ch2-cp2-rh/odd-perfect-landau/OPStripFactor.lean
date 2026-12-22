import OPSixCube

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

/-- Split a divisor of xy between the two factors. Scaling the
    greatest common divisor of a and x by y makes it a multiple of a. -/
theorem op_strip_factor (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : am_mul Q e o x y u) (au : CountDvd Q e o a u) :
    ∃ b c, rc_count Q e o b ∧ rc_count Q e o c ∧ am_mul Q e o b c a ∧
      CountDvd Q e o b x ∧ CountDvd Q e o c y := by
  rcases hs_row_cases w x o with xo|nx
  · exact ⟨a,e,ha,count_one w,am_one_right w (cd_axis w ha),cd_zero w ha xo,
      y,hy,am_one_left⟩
  obtain ⟨b,hb,⟨c,hc,bc⟩,bx,scale⟩ := count_gcd w ha hx
  have nb : ¬ SameRow Q b o := by
    obtain ⟨k,_,bk⟩ := bx
    exact fun bo => nx ((am_zero w bk).mpr (.inl bo))
  obtain ⟨s,_,ay⟩ := cd_mul w ha hy
  obtain ⟨v,_,bv⟩ := cd_mul w hb hy
  have av := scale a y s u v ha hy (aq_comm w ay (cd_axis w hy))
    (aq_comm w xy (cd_axis w hy)) (aq_comm w bv (cd_axis w hy)) ⟨y,hy,ay⟩ au
  exact ⟨b,c,hb,hc,bc,bx,op_unscale w nb hc bc bv av⟩

#print axioms op_strip_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
