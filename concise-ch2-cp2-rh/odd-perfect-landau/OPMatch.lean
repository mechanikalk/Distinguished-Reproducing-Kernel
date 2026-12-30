import OPFiltered

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Match the prescribed remainder modulo r while retaining every
    small prime outside r. Adding (m+1)vr preserves both readings
    and puts the resulting count strictly beyond m. -/
theorem op_match (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k) :
    ∃ u, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ Smaller Q e o m u ∧
      CongruentCount Q e o r u k ∧
      ∀ p, CountPrime Q e o p → Within Q e o p m → (¬ CountDvd Q e o p r) →
        CountDvd Q e o p u := by
  obtain ⟨v,hv,nv,cop,all⟩ := op_filtered w hr nr hm
  obtain ⟨x,hx,xk,vx⟩ := crt_term w hr hv nr cop hk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,mj⟩ := plus m e
  have hj := rc_succ hm mj
  obtain ⟨a,ha,vr⟩ := cd_mul w hv hr
  obtain ⟨b,hb,aj⟩ := cd_mul w ha hj
  have nb := aq_live w aj (aq_live w vr nv nr) (roc_live w hm mj)
  obtain ⟨u,xb⟩ := plus x b
  have nu : ¬ SameRow Q u o := fun uo => nb (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hb) ((ag_rows w am_refl am_refl uo).mp xb)).2
  have jb := divisor_within w hj nb ⟨a,ha,aq_comm w aj (cd_axis w hj)⟩
  obtain ⟨d,hd,jd⟩ := within_trans w jb ⟨x,hx,an_swap w xb⟩
  obtain ⟨t,dt⟩ := plus d e
  have ab : CountDvd Q e o a b := ⟨j,hj,aj⟩
  have rb : CountDvd Q e o r b := cd_trans w ⟨v,hv,aq_comm w vr (cd_axis w hr)⟩ ab
  have vu := cd_add w vx (cd_trans w ⟨r,hr,vr⟩ ab) xb
  obtain ⟨l,hl,rl⟩ := rb
  have xu := residue_add_multiple w hx hr nr hl rl xb
  exact ⟨u,count_add w hx hb xb,nu,⟨t,rc_succ hd dt,roc_live w hd dt,
    az_rotate w mj (an_swap w dt) jd⟩,residue_trans w hr (residue_symm xu) xk,
    fun p hp pm miss => cd_trans w (all p hp pm miss) vu⟩

#print axioms op_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
