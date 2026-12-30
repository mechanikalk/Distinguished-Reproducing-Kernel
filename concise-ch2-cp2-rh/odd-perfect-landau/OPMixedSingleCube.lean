import OPMixedStrict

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

variable {l' : X}

/-- Scaling 10p < 3v by y with 2y = p+1 and yv = m
    places 5p² below 3m in the single occurrence case. -/
theorem op_mixed_single_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q t d l')
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n) (free : ¬ CountDvd Q e o p m)
    (pp : am_mul Q e o p p a) (fa : am_mul Q e o l' a b)
    (tm : am_mul Q e o t m g) : Smaller Q e o b g := by
  have pn : CountDvd Q e o p n := ⟨m,hm,pm⟩
  obtain ⟨i,q,prime,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have pe := (divisor_prime w hp prime).2
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hf := count_add w ht hd five
  have bd := residue_add_right w hd (roc_live w (count_one w) two)
    (op_odd w two hp.1 op') (count_one w) pe two
  obtain ⟨y,hy,dy⟩ := residue_dvd_transport w hd (residue_symm bd) (cd_self w hd)
  have nm : ¬ SameRow Q m o := fun mo => read.1 ((am_zero w pm).mpr (.inr mo))
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩)
  obtain ⟨j,u,base,_⟩ := divisor_read_exists w hm nm
  obtain ⟨v,hv,pv,yv⟩ := (op_exchange w two hp (rpow_one w (cd_axis w hp.1))
    pm free prime base read hy dy).mp perfect
  have ny : ¬ SameRow Q y o := fun yo => nm ((am_zero w yv).mpr (.inl yo))
  obtain ⟨x,hx,fp⟩ := cd_mul w hf hp.1
  obtain ⟨z,hz,dx⟩ := cd_mul w hd hx
  obtain ⟨r,_,tv⟩ := cd_mul w ht hv
  have low := op_mixed_strict w two three four five base om hp hv pv pe hy dy yv pm odd fp dx tv
  obtain ⟨k,_,zy⟩ := cd_mul w hz hy
  have ry := am_compose w tv (aq_comm w yv (cd_axis w hv)) tm
  have kg := op_growth_three_scale w hy ny low (aq_comm w zy (cd_axis w hy))
    (aq_comm w ry (cd_axis w hy))
  have xq := op_reassociate w (aq_comm w dx (cd_axis w hx)) dy zy
  have bx := ag_distrib w pe (am_compose w fp pp fa) (am_one_right w (cd_axis w hx)) xq
  have hb := count_mul w hf (count_mul w hp.1 hp.1 pp) fa
  exact (op_bound w (count_mul w ht hm tm) hb).resolve_left fun gb =>
    read_no_back w kg (within_trans w gb ⟨x,hx,bx⟩)

#print axioms op_mixed_single_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
