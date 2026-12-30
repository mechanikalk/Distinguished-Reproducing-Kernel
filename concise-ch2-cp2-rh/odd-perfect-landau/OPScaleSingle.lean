import OPScaleRemainder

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


/-- When p occurs once, the same odd multiplier reads σ(m)=pv
    and 2m=(p+1)v. The ceiling n ≤ Kp³ implies m ≤ Kp² and
    therefore pv ≤ 2Kp², giving v ≤ (2K)p. -/
theorem op_scale_single {K H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hK : rc_count Q e o K) (kd : am_mul Q e o K d H)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n) (free : ¬ CountDvd Q e o p m)
    (pp : am_mul Q e o p p a) (pa : am_mul Q e o p a y) (ky : am_mul Q e o K y x)
    (nk : Within Q e o n x) :
    ∃ i q j u v z U, DivisorRead Q e o p i q ∧ IntrinsicSum Q p e q ∧
      DivisorRead Q e o m j u ∧ rc_count Q e o v ∧ (¬ CountDvd Q e o d v) ∧
      am_mul Q e o p v u ∧ IntrinsicSum Q m m z ∧ am_mul Q e o q v z ∧
      am_mul Q e o H p U ∧ Within Q e o v U := by
  obtain ⟨i,q,prime,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have pe := (divisor_prime w hp prime).2
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp ⟨m,hm,pm⟩)
  have one := count_one w
  have hd := rc_succ one two
  have bd := residue_add_right w hd (roc_live w one two) (op_odd w two hp.1 op') one pe two
  obtain ⟨b,hb,db⟩ := residue_dvd_transport w hd (residue_symm bd) (cd_self w hd)
  have nm : ¬ SameRow Q m o := fun mo => read.1 ((am_zero w pm).mpr (.inr mo))
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  obtain ⟨v,hv,pv,bv⟩ := (op_exchange w two hp (rpow_one w (cd_axis w hp.1))
    pm free prime base read hb db).mp perfect
  have ov : ¬ CountDvd Q e o d v := fun dv =>
    om (cd_trans w dv ⟨b,hb,aq_comm w bv (cd_axis w hv)⟩)
  obtain ⟨z,_,dm⟩ := cd_mul w hd hm
  have qv := am_compose w db bv dm
  have uz := ad_right w (an_group w) pe pv am_one_left qv
  obtain ⟨l,hl,ka⟩ := cd_mul w hK (count_mul w hp.1 hp.1 pp)
  obtain ⟨r,_,kp⟩ := cd_mul w hK hp.1
  have pl := op_reassociate w (aq_comm w kp (cd_axis w hp.1)) ka (am_compose w kp pa ky)
  have ml := op_limit_cancel w hp.1 hp.2.1 hm hl pm pl nk
  obtain ⟨U,hU,hu⟩ := cd_mul w (count_mul w hK hd kd) hp.1
  obtain ⟨t,_,dl⟩ := cd_mul w hd hl
  have ht := am_compose w (aq_comm w kd (cd_axis w hd)) ka dl
  have pu := aq_comm w (am_compose w hu pp ht) (cd_axis w hp.1)
  exact ⟨i,q,j,u,v,z,U,prime,pe,base,hv,ov,pv,(ri_double w two).mp dm,qv,hu,
    op_limit_cancel w hp.1 hp.2.1 hv hU pv pu
      (within_trans w ⟨v,hv,uz⟩ (op_within_mul w hd ml dm dl))⟩

#print axioms op_scale_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
