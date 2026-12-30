import OPFirstRowReturn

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

/-- If the positive difference were the donor power, then the
    predecessor of (r−1)j would divide that power. It would return
    at the odd length of the donor sum while reading minus one
    at every prime of j. -/
theorem op_donor_unequal (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (ob : ¬ CountDvd Q e o d b)
    (hj : rc_count Q e o j) (oj : ¬ CountDvd Q e o d j)
    (jb : CountDvd Q e o j b) (nj : ¬ SameRow Q j e)
    (hi : rc_count Q e o i) (ji : am_mul Q e o j i v)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (lv : am_mul Q e o l v n) (ig : IntrinsicSum Q i g n) : ¬ SameRow Q g a := by
  intro ga
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have live : ¬ SameRow Q j o := fun jo => oj (cd_zero w hd jo)
  obtain ⟨q,hq,qj⟩ := count_prime_factor w hj live nj
  have oq : ¬ CountDvd Q e o d q := fun dq => oj (cd_trans w dq qj)
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨s,hs,lj⟩ := cd_mul w hl hj
  obtain ⟨u,hu,ue⟩ := (rc_cases hs).resolve_left (aq_live w lj nl live)
  obtain ⟨t,_,ui⟩ := cd_mul w hu hi
  have si := am_compose w lj ji lv
  have it := ad_right w (an_group w) (an_swap w ue) am_one_left ui si
  have ta := am_trans ((an_group w).cancel it ig am_refl) ga
  have ua : CountDvd Q e o u a := ⟨i,hi,am_move w ui am_refl am_refl ta⟩
  obtain ⟨f',rf⟩ := op_local_factor w hr pow hu ua
  obtain ⟨m,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨x,_,ra⟩ := cd_mul w hr.1 (count_read_counts w power.2).1
  have xe := (op_power_hit w hr hq pow power ra ke).1.mpr (.inr (cd_trans w qj jb))
  obtain ⟨y,_,um,ye⟩ := op_local_iterate w hq.1 hq.2.1 (rpow_succ pow ke ra) xe rf
  have qs := cd_trans w qj (show CountDvd Q e o j s from ⟨l,hl,aq_comm w lj (cd_axis w hj)⟩)
  have dm := op_negate_power w two hq oq hu ue qs um ye
  have bm := op_power_residue w hr pow power hd nd (op_odd w two hr.1 odd) ke
  exact ob (residue_dvd_transport w hd (residue_symm bm) dm)

#print axioms op_donor_unequal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
