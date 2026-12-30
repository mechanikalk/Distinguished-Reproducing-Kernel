import OPMixedPart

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


/-- In either case the prime q lies below r^(m+2).
    The multiplier of the inner sum fits in u, and 2u fits in r. -/
theorem op_mixed_base {U V D' P' S Z W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (ha : rc_count Q e o a) (da : IntrinsicSum Q d a r)
    (hu : rc_count Q e o u) (uu : IntrinsicSum Q u u U) (ur : Within Q e o U r)
    (hg : rc_count Q e o g) (gu : Within Q e o g u) (dg : am_mul Q e o d g D')
    (pv : rpow_at Q e o D' v P') (ap : am_mul Q e o a P' S)
    (ss : IntrinsicSum Q S S Z) (small : Within Q e o q u ∨ Within Q e o q Z)
    (hm : rc_count Q e o m) (vm : Within Q e o v m)
    (me : IntrinsicSum Q m e V) (ve : IntrinsicSum Q V e i)
    (pw : rpow_at Q e o r i W) : Within Q e o q W := by
  have hd := rc_succ (count_one w) two
  have hD := count_mul w hd hg dg
  have dr := op_twice w (count_one w) hr.2.1 ⟨r,hr.1,am_one_left⟩ hr.2.2.1 two
  rcases small with qu|qz
  · have ei : Within Q e o e i := ⟨V,rc_succ hm me,an_swap w ve⟩
    exact within_trans w qu (within_trans w ⟨u,hu,uu⟩ (within_trans w ur
      (op_cap_envelope_exp w hr.1 hr.2.1 (rpow_one w (cd_axis w hr.1)) pw ei)))
  have Dr := within_trans w (op_within_mul w hd gu dg ((ri_double w two).mpr uu)) ur
  obtain ⟨B,_,rb,_⟩ := rpow_total w (cd_axis w hr.1) hm
  obtain ⟨C,_,rc',_⟩ := rpow_total w (cd_axis w hr.1) (rpow_count pv)
  have pb := within_trans w (op_pow_base w hD pv rc' Dr)
    (op_cap_envelope_exp w hr.1 hr.2.1 rc' rb vm)
  obtain ⟨F,_,rf⟩ := cd_mul w hr.1 (op_period_power_count w hr.1 rb)
  have sf := op_mul_limits w hr.1 (op_period_power_count w hD pv)
    ⟨d,hd,an_swap w da⟩ pb ap rf
  have hs := count_mul w ha (op_period_power_count w hD pv) ap
  exact within_trans w qz (op_mul_limits w hr.1 hs dr sf ((ri_double w two).mpr ss)
    ((rpow_step w (rpow_succ rb me rf) ve).mp pw))

#print axioms op_mixed_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
