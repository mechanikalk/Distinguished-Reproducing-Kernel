import OPDonorLimit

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

/-- A repeated prime satisfies the stronger fourth-power bound.
    For a single occurrence, scale the donor comparison by the prime. -/
theorem op_prime_cubic (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b) (tn : am_mul Q e o t n z) :
    Smaller Q e o b z := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hn := (count_read_counts w read.2).1
  have ha := count_mul w hp.1 hp.1 pp
  obtain ⟨m,hm,pm⟩ := pn
  rcases cd_decide w hp.1 hm with ⟨k,hk,pk⟩|free
  · have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
    have an : CountDvd Q e o a n := ⟨k,hk,am_compose w pp pk pm⟩
    obtain ⟨h,hh,aa⟩ := cd_mul w ha ha
    obtain ⟨y,_,th⟩ := cd_mul w ht hh
    have yn := op_triple_limit w two three four five read odd perfect hp pow
      (roc_live w (count_one w) two) an aa th
    have na := aq_live w pp hp.2.1 hp.2.1
    have nh := aq_live w aa na na
    have nt := roc_live w hd three
    have hb := count_mul w ha hp.1 ap
    have bh := divisor_within w hb nh ⟨p,hp.1,am_compose w ap pp aa⟩
    have hy := divisor_within w hh (aq_live w th nt nh) ⟨t,ht,aq_comm w th (cd_axis w hh)⟩
    have nz := divisor_within w hn (aq_live w tn nt read.1) ⟨t,ht,aq_comm w tn (cd_axis w hn)⟩
    exact (op_bound w (count_mul w ht hn tn) hb).resolve_left
      (fun zb => read_no_back w yn (within_trans w (within_trans w nz zb) (within_trans w bh hy)))
  obtain ⟨y,_,tm⟩ := cd_mul w ht hm
  obtain ⟨u,hu,nu,au⟩ := op_donor_limit w two three read odd perfect hp hm pm free pp tm
  obtain ⟨v,hv,pv⟩ := cd_mul w hp.1 hu
  have py := op_reassociate w pm (aq_comm w tm (cd_axis w hm)) (aq_comm w tn (cd_axis w hn))
  exact ⟨v,hv,aq_live w pv hp.2.1 nu,ag_distrib w au (aq_comm w ap (cd_axis w hp.1)) pv py⟩

#print axioms op_prime_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
