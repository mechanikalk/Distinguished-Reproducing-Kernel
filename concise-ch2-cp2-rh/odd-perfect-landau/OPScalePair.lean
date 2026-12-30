import OPScaleLinear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- When r does not divide T, any common multiple of A=r^k and T contains AT. -/
theorem op_scale_pair (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (ht : rc_count Q e o t) (rt : ¬ CountDvd Q e o r t)
    (at' : am_mul Q e o a t c) (az : CountDvd Q e o a z)
    (tz : CountDvd Q e o t z) : CountDvd Q e o c z := by
  obtain ⟨x,hx,tx⟩ := tz
  obtain ⟨y,hy,ay⟩ := op_power_cancel w hr pow ht hx rt tx az
  exact ⟨y,hy,am_compose w (aq_comm w at' (cd_axis w ht)) ay tx⟩

/-- If AT divides v then AT ≤ v ≤ Kp < 2KA by the geometric sum. -/
theorem op_scale_free {K J U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K)
    (kd : am_mul Q e o K d J) (kp : am_mul Q e o K p U) (vk : Within Q e o v U)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (ht : rc_count Q e o t) (at' : am_mul Q e o a t c)
    (cv : CountDvd Q e o c v) : Smaller Q e o t J := by
  have one := count_one w
  have hd := rc_succ one two
  have nK : ¬ SameRow Q K o := by
    intro ko
    obtain ⟨x,hx,vx⟩ := vk
    exact nv (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hx)
      ((ag_rows w am_refl am_refl ((am_zero w kp).mpr (.inl ko))).mp vx)).1
  have ha := (count_read_counts w power.2).1
  have nb := (divisor_prefix_live w ha power.2 power.1).2
  obtain ⟨g,hg,da⟩ := cd_mul w hd ha
  obtain ⟨s,_,kg⟩ := cd_mul w hK hg
  have dr := op_twice w one hr.2.1 ⟨r,hr.1,am_one_left⟩ hr.2.2.1 two
  have pg := op_limit_strict w hp.1 hg (divisor_within w hp.1 nb ⟨j,hj,pj⟩)
    (op_scan_ceiling w hr pow power one two dr am_one_left da)
  refine (op_bound w (count_mul w hK hd kd) ht).resolve_left fun jt =>
    read_no_back w (op_growth_three_scale w hK nK pg kp kg) ?_
  exact within_trans w (op_within_mul w ha jt (aq_comm w (am_compose w kd da kg) (cd_axis w ha)) at')
    (within_trans w (divisor_within w (count_mul w ha ht at') nv cv) vk)

#print axioms op_scale_pair
#print axioms op_scale_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
