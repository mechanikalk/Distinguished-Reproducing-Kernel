import OPPrimeScaleFloor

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

/-- At 25 the product 4·25³ is the square of 10·25.
    Its tenfold multiple already lies below the power at 24. -/
theorem op_prime_scale_base (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e a)
    (gg : am_mul Q e o a a g) (ig : IntrinsicSum Q i e g)
    (ll : am_mul Q e o g g x) (cube : am_mul Q e o g x y)
    (lc : am_mul Q e o l y z) (di : rpow_at Q e o d i u) : Smaller Q e o z u := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have ha := rc_succ hl five
  have na := roc_live w hl five
  have hg := count_mul w ha ha gg
  have ng := aq_live w gg na na
  obtain ⟨b,hb,da⟩ := cd_mul w hd ha
  obtain ⟨c,_,lg⟩ := cd_mul w hl hg
  have bb := aq_quad w (op_four w two three four) gg da da lg
  obtain ⟨m,hm,bg⟩ := cd_mul w hb hg
  have mm := aq_quad w bb ll bg bg (am_compose w lg cube lc)
  have hz := count_mul w hm hm mm
  obtain ⟨r,_,bz⟩ := cd_mul w hb hz
  have gap := op_growth_five_base w two three four five gg da ig di bg mm bz
  have nb := aq_live w da (roc_live w (count_one w) two) na
  have nm := aq_live w bg nb ng
  have nr := aq_live w bz nb (aq_live w mm nm nm)
  exact op_limit_strict w hz (op_period_power_count w hd di)
    (divisor_within w hz nr ⟨b,hb,aq_comm w bz (cd_axis w hz)⟩) gap

#print axioms op_prime_scale_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
