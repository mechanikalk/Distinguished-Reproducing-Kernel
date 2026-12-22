import OPDonorDouble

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

/-- If p occurs once, the complement itself exceeds p².
    Indeed 2p < v gives 2p² < pv and pv+v = 2m. -/
theorem op_single_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n) (free : ¬ CountDvd Q e o p m)
    (pp : am_mul Q e o p p a) : Smaller Q e o a m := by
  have pn : CountDvd Q e o p n := ⟨m,hm,pm⟩
  obtain ⟨i,q,prime,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have pe := (divisor_prime w hp prime).2
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have hd := rc_succ (count_one w) two
  have bd := residue_add_right w hd (roc_live w (count_one w) two)
    (op_odd w two hp.1 op') (count_one w) pe two
  obtain ⟨y,hy,dy⟩ := residue_dvd_transport w hd (residue_symm bd) (cd_self w hd)
  have nm : ¬ SameRow Q m o := fun mo => read.1 ((am_zero w pm).mpr (.inr mo))
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  obtain ⟨v,hv,pv,yv⟩ := (op_exchange w two hp (rpow_one w (cd_axis w hp.1))
    pm free prime base read hy dy).mp perfect
  obtain ⟨z,_,dp⟩ := cd_mul w hd hp.1
  have low := op_donor_double w two three four base om hp hv pv pe hy dy yv pm odd dp
  have ha := count_mul w hp.1 hp.1 pp
  obtain ⟨g,_,da⟩ := cd_mul w hd ha
  obtain ⟨r,_,dm⟩ := cd_mul w hd hm
  have zp := am_compose w dp pp da
  have gu := op_growth_three_scale w hp.1 hp.2.1 low (aq_comm w zp (cd_axis w hp.1)) pv
  have ur := ad_right w (an_group w) pe pv am_one_left (am_compose w dy yv dm)
  exact (op_bound w hm ha).resolve_left fun ma =>
    read_no_back w gu (within_trans w ⟨v,hv,ur⟩ (op_within_mul w hd ma dm da))

#print axioms op_single_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
