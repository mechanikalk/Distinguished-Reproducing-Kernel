import AbcSpacingLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c n v x y H C W b A B z D' r s h : X}

/-- Multiply the two bounds and regroup their product as (HC)(cn)v.
    Only the middle product cn needs the additional comparison with W. -/
theorem abc_occurrence_combine (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hn : rc_count Q e o n) (hv : rc_count Q e o v)
    (hx : rc_count Q e o x) (hH : rc_count Q e o H)
    (hC : rc_count Q e o C) (hW : rc_count Q e o W)
    (cv : am_mul Q e o c v b) (Hb : am_mul Q e o H b A) (Cn : am_mul Q e o C n B)
    (xA : Within Q e o x A) (yB : Within Q e o y B)
    (cn : am_mul Q e o c n z) (zW : Within Q e o z W)
    (HC : am_mul Q e o H C D') (xy : am_mul Q e o x y r)
    (Wv : am_mul Q e o W v s) (Ds : am_mul Q e o D' s h) : Within Q e o r h := by
  have hz := count_mul w hc hn cn
  have hD := count_mul w hH hC HC
  obtain ⟨t,ht,zv⟩ := cd_mul w hz hv
  have axis := cd_axis w hv
  have bn := am_compose w (aq_comm w cv axis) cn (aq_comm w zv axis)
  obtain ⟨u,_,Dt⟩ := cd_mul w hD ht
  have ru := abc_mul_mono w hx (count_mul w hC hn Cn) xA yB xy (aq_quad w HC bn Hb Cn Dt)
  have ts := abc_mul_mono w hz hv zW (abc_within_self w v) zv Wv
  exact within_trans w ru (abc_mul_mono w hD (count_mul w hW hv Wv)
    (abc_within_self w D') ts Dt Ds)

#print axioms abc_occurrence_combine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
