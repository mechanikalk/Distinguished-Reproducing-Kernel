import OPHeptDonorLength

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
variable {F S T J : X}

/-- Remove the full power supplying seven. Its exponent is two
    or six. The remaining square reads a divisor of the given power. -/
theorem op_hept_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d) (rt : ¬ SameRow Q r T)
    (pow : rpow_at Q e o r k a) (ta : am_mul Q e o T a u)
    (base : DivisorRead Q e o m j u) (odd : ¬ CountDvd Q e o d m)
    (tm : CountDvd Q e o T m) :
    ∃ q y v i z h b n c s J, CountPrime Q e o q ∧ (¬ SameRow Q q T) ∧
      (SameRow Q J d ∨ SameRow Q J S) ∧ rpow_at Q e o q J y ∧ am_mul Q e o y v m ∧
      DivisorRead Q e o y i z ∧ rpow_at Q e o r h b ∧ am_mul Q e o T b z ∧
      CountDvd Q e o r z ∧ rc_count Q e o n ∧ am_mul Q e o n n v ∧
      DivisorRead Q e o v c s ∧ CountDvd Q e o s a := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have prime := op_seven_prime w two three four seven
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have diff : ¬ SameRow Q r d := fun eq => rd (cd_move w (cd_self w hr.1) am_refl eq)
  have dr := op_distinct_free w hr pd diff
  have low := op_seven_base w two three four five six seven hr dr pow base odd tm ta
  have miss : ¬ CountDvd Q e o r t := fun hit => read_no_back w
    ⟨l,rc_succ ht four,roc_live w ht four,seven⟩
    (within_trans w low (divisor_within w hr.1 (roc_live w hd three) hit))
  have da : ¬ CountDvd Q e o d a := fun hit =>
    (multiplicity_support w pd ((multiplicity_power w hr pow d).2 diff)).mp hit am_refl
  have ha := op_period_power_count w hr.1 pow
  have ou : ¬ CountDvd Q e o d u := fun du =>
    da ((count_euclid w pd prime.1 ha ta du).resolve_left (fun dt => odd (cd_trans w dt tm)))
  obtain ⟨q,l',g',n,w',hq,qm,qt,tl,pg,read,tw⟩ := op_donor w base prime ⟨a,ha,ta⟩
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qm)
  obtain ⟨J,y,v,i,z,c,s,tj,full,yv,_,scan,rest,_,zs⟩ := op_split_read w hq base
  have same := rpow_congr w pg full am_refl (tally_unique w (hit_weight w q) tl tj)
  have tz := cd_move w tw am_refl (divisor_read_unique w read scan same).2
  obtain ⟨hv,_,hs⟩ := count_read_counts w rest.2
  obtain ⟨hy,_,hz⟩ := count_read_counts w scan.2
  have dj := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => ou (op_supplies w two base odd hq tj miss))
  have len := op_hept_donor_length w two three four five six seven hr dr rt miss pow ta
    hq oq qt full scan dj tz ⟨s,hs,zs⟩
  have rz := op_hept_donor_hit w two three four five six seven hr rt pow ta hq oq
    full scan dj tz ⟨s,hs,zs⟩
  obtain ⟨b,hb,tb⟩ := tz
  obtain ⟨a',_,bs⟩ := cd_mul w hb hs
  have eq := (am_cancel w prime.2.1 (op_reassociate w tb bs zs) ta).mpr am_refl
  have prod := am_move w bs am_refl am_refl eq
  obtain ⟨h,rh⟩ := op_local_factor w hr pow hb ⟨s,hs,prod⟩
  have sa : CountDvd Q e o s a := ⟨b,hb,aq_comm w prod (cd_axis w hs)⟩
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩)
  have os : ¬ CountDvd Q e o d s := fun ds => ou (cd_trans w ds ⟨z,hz,aq_comm w zs (cd_axis w hs)⟩)
  obtain ⟨n,hn,nn⟩ := (op_square_read w two rest ov).mp os
  exact ⟨q,y,v,i,z,h,b,n,c,s,J,hq,qt,len,full,yv,scan,rh,tb,rz,hn,nn,rest,sa⟩

#print axioms op_hept_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
