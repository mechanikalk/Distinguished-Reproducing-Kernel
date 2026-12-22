import OPInsideBatch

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

/-- Every positive even input lies in the window on its own side. -/
theorem op_inside_end (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (tn : am_mul Q e o t n s) (gl : am_mul Q e o h a g) : Within Q e o s g := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have ha := count_mul w hx hx xx
  have da := divisor_within w hd (aq_live w xx nx nx) (cd_trans w dx ⟨x,hx,xx⟩)
  obtain ⟨b,_,ta⟩ := cd_mul w ht ha
  obtain ⟨c,_,dc⟩ := cd_mul w hd ha
  have tc := within_trans w (show Within Q e o t l from ⟨e,count_one w,four⟩)
    (op_within_mul w hd da (op_four w two three four) dc)
  have bt := ag_distrib w ae ta (am_one_right w (cd_axis w ht)) tn
  have bc := ad_right w (an_group w) (az_rotate w four two five) ta dc gl
  exact op_limit_add w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ tc bt bc

#print axioms op_inside_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
