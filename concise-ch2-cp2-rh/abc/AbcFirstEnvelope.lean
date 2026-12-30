import AbcColumnContrast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m a c z d i j n r s u A C Z : X}

/-- Reserve m copies of the first summand above the current height. -/
def AbcFirstEnvelope (Q : X → X → Prop) (e o m a c z : X) : Prop :=
  ∃ r s, am_mul Q e o m a r ∧ IntrinsicSum Q c r s ∧ Within Q e o s z

theorem abc_first_env_le (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (env : AbcFirstEnvelope Q e o m a c z) : Within Q e o c z := by
  obtain ⟨p,q,mp,cp,qz⟩ := env
  exact within_trans w ⟨p,count_mul w hm ha mp,cp⟩ qz

/-- Write k = 4ma and u = a+c. The old comparison gives u+k ≤ z,
    and the transformed product mA equals kc. Thus C+mA is bounded
    by (u+k)u, which is at most the square of z. -/
theorem abc_first_envelope (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ha : rc_count Q e o a)
    (hc : rc_count Q e o c) (hz : rc_count Q e o z)
    (hm : rc_count Q e o m) (dm : am_mul Q e o d m i)
    (di : am_mul Q e o d i j) (jn : IntrinsicSum Q j e n)
    (env : AbcFirstEnvelope Q e o n a c z)
    (ac : am_mul Q e o a c r) (dr : am_mul Q e o d r s)
    (ds : am_mul Q e o d s A) (plus : IntrinsicSum Q a c u)
    (uu : am_mul Q e o u u C) (zz : am_mul Q e o z z Z) :
    AbcFirstEnvelope Q e o m A C Z := by
  obtain ⟨p,q,na,cp,qz⟩ := env
  have hd := rc_succ (count_one w) two
  have hj := count_mul w hd (count_mul w hd hm dm) di
  have hA := count_mul w hd (count_mul w hd (count_mul w ha hc ac) dr) ds
  obtain ⟨k,hk,ja⟩ := cd_mul w hj ha
  have ka := ad_right w (an_group w) jn ja am_one_left na
  have uk := an_swap w (az_rotate w ka plus (an_swap w cp))
  have uz := within_trans w (show Within Q e o u q from ⟨k,hk,uk⟩) qz
  obtain ⟨h,_,dd⟩ := cd_mul w hd hd
  obtain ⟨t,_,mA⟩ := cd_mul w hm hA
  have mh := aq_comm w (am_compose w dd dm di) (cd_axis w hm)
  have jr := am_compose w mh (am_compose w dd dr ds) mA
  have kc := am_compose w ja ac jr
  have hu := count_add w ha hc plus
  have hq := count_add w hu hk uk
  obtain ⟨v,_,ku⟩ := cd_mul w hk hu
  obtain ⟨x,_,qu⟩ := cd_mul w hq hu
  obtain ⟨y,Ct⟩ := (an_group w).reversible.toProbeSum.total C t
  have tv := abc_mul_mono w hk hu (abc_within_self w k) ⟨a,ha,an_swap w plus⟩ kc ku
  have yx := abc_slope_add w (abc_within_self w C) tv Ct (ad_right w (an_group w) uk uu ku qu)
  exact ⟨t,y,mA,Ct,within_trans w yx (abc_mul_mono w hq hz qz uz qu zz)⟩

#print axioms AbcFirstEnvelope
#print axioms abc_first_env_le
#print axioms abc_first_envelope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
