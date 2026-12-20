import OPDonorWeight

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

/-- At a single occurrence, σ(m) = pv and 2m = (p+1)v.
    Multiplying 2p < 3v by p gives 2p² < 3pv ≤ 6m. -/
theorem op_donor_limit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n) (free : ¬ CountDvd Q e o p m)
    (pp : am_mul Q e o p p a) (tm : am_mul Q e o t m y) : Smaller Q e o a y := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have pow := rpow_one w (cd_axis w hp.1)
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  obtain ⟨z,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  obtain ⟨om,miss⟩ := (op_missing_double w two hp pow hm mm pm (cd_self w hp.1) free).mp odd
  obtain ⟨j,u,base,_,hu,_⟩ := divisor_read_exists w hm nm
  obtain ⟨v,g,x,gcd,pv,hg,ug,pg,xv⟩ :=
    (op_completion w hp pow base pm read mm miss).mp perfect
  obtain ⟨h,q,power,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have pe := (divisor_prime w hp power).2
  have qv := op_ratio_test w hp pow power hu gcd.1 pv hg ug pg xv
  have nv : ¬ SameRow Q v o := fun vo => miss (cd_zero w hp.1 ((am_zero w qv).mpr (.inr vo)))
  obtain ⟨i,_,dp⟩ := cd_mul w hd hp.1
  obtain ⟨r,_,tv⟩ := cd_mul w ht gcd.1
  have ir := op_donor_compare w two three base om hp gcd.1 nv pv pe qv mm dp tv
  have ha := count_mul w hp.1 hp.1 pp
  obtain ⟨l,_,da⟩ := cd_mul w hd ha
  obtain ⟨b,_,tu⟩ := cd_mul w ht hu
  have ip := am_compose w dp pp da
  have rp := am_compose w tv (aq_comm w pv (cd_axis w gcd.1)) tu
  have lp := op_growth_three_scale w hp.1 hp.2.1 ir
    (aq_comm w ip (cd_axis w hp.1)) (aq_comm w rp (cd_axis w hp.1))
  obtain ⟨k,_,tz⟩ := cd_mul w ht (count_add w hm hm mm)
  have dy := (ri_double w two).mpr (ag_distrib w mm tm tm tz)
  apply (op_bound w (count_mul w ht hm tm) ha).resolve_left
  intro ya
  exact read_no_back w lp (within_trans w (op_within_mul w ht ⟨g,hg,ug⟩ tu tz)
    (op_within_mul w hd ya dy da))

#print axioms op_donor_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
