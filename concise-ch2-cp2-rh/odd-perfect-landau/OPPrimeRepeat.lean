import OPFiveSplit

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

/-- When g is prime and p is one modulo g, repeating a length
    g times multiplies the divisor reading by a multiple of g. -/
theorem op_prime_repeat (w : rw_marked Q e o f M D P)
    (ht : CountPrime Q e o t) (hd : rc_count Q e o d) (dt : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (pt : CongruentCount Q e o t p e)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e j) (tj : am_mul Q e o t j x)
    (tb : am_mul Q e o t b y) :
    ∃ n r i s, rpow_at Q e o p n r ∧ IntrinsicSum Q n e x ∧ CountDvd Q e o a r ∧
      DivisorRead Q e o r i s ∧ CountDvd Q e o y s := by
  have law := an_group w
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨u,hu,ue⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nu : ¬ SameRow Q u o := fun uo => hp.2.2.1 (am_rev ((rc_add_zero w uo).mp (an_swap w ue)))
  have tu := residue_gap_dvd w ht.1 hu (an_swap w ue) (residue_symm pt)
  obtain ⟨g,hg,ub⟩ := cd_mul w hu hb
  obtain ⟨z,hz,pa⟩ := cd_mul w hp.1 ha
  have gz := op_geometric w hp pow power ue pa ub
  have pz := rpow_succ pow ke pa
  obtain ⟨c,_,prev,_⟩ := rpow_total w (cd_axis w hz) hd
  have hc := op_period_power_count w hz prev
  obtain ⟨v,_,zc⟩ := cd_mul w hz hc
  have nextPow := rpow_succ prev dt zc
  obtain ⟨m,l,q,f',_,_,_,hm,gm,tl,gq,ef,_⟩ :=
    op_return_triangle w ht hg (cd_trans w tu ⟨b,hb,ub⟩) (an_swap w gz) nextPow
  have tq := cd_add w (cd_self w ht.1) (cd_trans w tu (cd_trans w
    (show CountDvd Q e o u g from ⟨b,hb,ub⟩) ⟨m,hm,gm⟩)) tl
  have hj := rc_succ (rpow_count pow) ke
  obtain ⟨l',_,dj⟩ := cd_mul w hd hj
  have lj := ad_right w law dt dj am_one_left tj
  obtain ⟨n,lk⟩ := law.reversible.toProbeSum.total l' k
  have ne := an_swap w (az_rotate w (an_swap w ke) (an_swap w lk) (an_swap w lj))
  obtain ⟨r,hr,ca⟩ := cd_mul w hc ha
  have pr := rpow_add w (op_iterated_power w pz prev (aq_comm w dj (cd_axis w hj))) pow lk ca
  have nr := (tally_input w ((multiplicity_power w hp pr p).1 am_refl)).2
  obtain ⟨i,s,scan,_,hs,_⟩ := divisor_read_exists w hr nr
  obtain ⟨v',_,pp⟩ := cd_mul w hp.1 hr
  obtain ⟨a',_,us⟩ := cd_mul w hu hs
  have last := op_geometric w hp pr scan ue pp us
  have eq := rpow_congr w (op_iterated_power w pz nextPow (aq_comm w tj (cd_axis w hj)))
    (rpow_succ pr ne pp) am_refl am_refl
  have same := rc_injective w (an_swap w ef) last eq
  have hq := count_add w ht.1 (count_mul w hg hm gm) tl
  obtain ⟨c',_,bq⟩ := cd_mul w hb hq
  have cs := (am_cancel w nu (op_reassociate w ub bq gq) us).mpr same
  exact ⟨n,r,i,s,pr,ne,⟨c,hc,aq_comm w ca (cd_axis w ha)⟩,scan,
    op_pair_dvd w ht.1 hq (cd_self w hb) tq (aq_comm w tb (cd_axis w hb))
      (am_move w bq am_refl am_refl cs)⟩

#print axioms op_prime_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
