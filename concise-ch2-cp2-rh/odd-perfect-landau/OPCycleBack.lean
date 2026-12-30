import OPCycleCases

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

/-- Closing the three readings σ(a) = p, σ(x) = a and p+1 = 2x
    forces both missing coprimality conditions and hence perfection. -/
theorem op_cycle_back (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (read : DivisorRead Q e o n c s)
    (odd : ¬ CountDvd Q e o d n) (hp : CountPrime Q e o p) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (bp : SameRow Q b p) (second : DivisorRead Q e o x j u) (ua : SameRow Q u a)
    (pe : IntrinsicSum Q p e q) (xx : IntrinsicSum Q x x q)
    (ax : am_mul Q e o a x m) (pm : am_mul Q e o p m n) :
    IntrinsicSum Q n n s ∧ Smaller Q e o a p := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  have hx := (count_read_counts w second.2).1
  have hm := count_mul w ha hx ax
  have nm := aq_live w ax first.1 second.1
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ae := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
    exact hp.2.2.1 (am_trans (am_rev bp) (divisor_read_unique w first (readings_unit w).1 ae).2)
  have ra := (multiplicity_support w hr ((multiplicity_power w hr pow r).1 am_refl)).mpr nk
  have rn := cd_trans w (cd_trans w ra ⟨x,hx,ax⟩) ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
  have free : ¬ CountDvd Q e o r x := by
    intro rx
    obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
    have nl : ¬ SameRow Q l o := fun lo =>
      hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
    obtain ⟨i,hi,ie⟩ := (rc_cases hl).resolve_left nl
    have ni : ¬ SameRow Q i o := by
      intro io
      have el := (rc_add_zero w io).mp (an_swap w ie)
      have dr := (an_group w).single ((ag_rows w el am_refl am_refl).mp two) le
      exact odd (cd_move w rn (am_rev dr) am_refl)
    obtain ⟨y,_,ry⟩ := cd_mul w hr.1 ha
    obtain ⟨z,_,lb⟩ := cd_mul w hl hb
    have pb := am_move w (am_one_right w (cd_axis w hp.1)) am_refl am_refl (am_rev bp)
    have low := op_donor_back w hr ha hb (count_one w) hp pb pe (cd_add w rx rx xx)
      le lb ry (op_geometric w hr pow first le ry lb)
    exact read_no_back w ⟨i,hi,ni,an_swap w ie⟩ low
  obtain ⟨g,v,base,_⟩ := divisor_read_exists w hm nm
  obtain ⟨miss,bu⟩ := op_chain_product w hr pow free ax first second base
  have small : Smaller Q e o a p := by
    apply (op_bound w hp.1 ha).resolve_left
    intro pa
    obtain ⟨i,hi,ai⟩ := op_sum_bound w first
    have ap : Within Q e o a p := ⟨i,hi,(ag_rows w am_refl am_refl bp).mp ai⟩
    exact miss (cd_move w ra am_refl (am_trans (count_bound_antisymm w ap pa) (am_rev bp)))
  have rest : ¬ CountDvd Q e o p m := by
    intro hit
    have px := (count_euclid w hp ha hx ax hit).resolve_left
      (fun pa => read_no_back w small (divisor_within w hp.1 first.1 pa))
    obtain ⟨i,hi,pi⟩ := cd_diff w hp.1 (count_one w) (cd_self w hp.1) (cd_add w px px xx) pe
    exact hp.2.2.1 (factor_one w hp.1 hi pi).1
  obtain ⟨i,t,prime,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have qt := (an_group w).single pe (divisor_prime w hp prime).2
  have dx := (ri_double w two).mpr ((ag_rows w am_refl am_refl qt).mp xx)
  exact ⟨(op_exchange w two hp (rpow_one w (cd_axis w hp.1)) pm rest prime base read hx dx).mpr
    ⟨a,ha,am_move w bu bp ua am_refl,aq_comm w ax (cd_axis w hx)⟩,small⟩

#print axioms op_cycle_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
