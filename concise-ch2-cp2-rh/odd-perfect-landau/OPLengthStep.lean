import OPLength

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

/-- Write the excess over the chain length j as (p−1)x. At each
    successor x increases by the preceding divisor sum. Doubling
    this running count gives k·j modulo q whenever p agrees with one. -/
theorem op_length_step (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pe : CongruentCount Q e o q p e) (hm : rc_count Q e o m) (me : IntrinsicSum Q m e p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b) (ke : IntrinsicSum Q k e j) :
    ∃ x y z r, rc_count Q e o x ∧ am_mul Q e o m x y ∧ IntrinsicSum Q y j b ∧
      am_mul Q e o d x z ∧ am_mul Q e o k j r ∧ CongruentCount Q e o q z r := by
  have unit := (readings_unit w).1
  have hd := rc_succ (count_one w) two
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  refine rpow_induct pow (fun k a => ∀ h b j, DivisorRead Q e o a h b → IntrinsicSum Q k e j →
    ∃ x y z r, rc_count Q e o x ∧ am_mul Q e o m x y ∧ IntrinsicSum Q y j b ∧
      am_mul Q e o d x z ∧ am_mul Q e o k j r ∧ CongruentCount Q e o q z r)
    ?_ ?_ h b j power ke
  · intro k a ko ae _ b j first kj
    have be := (divisor_read_unique w first unit ae).2
    have ej := (rc_add_zero w ko).mp (an_swap w kj)
    exact ⟨o,o,o,o,rc_null am_refl,am_zero_right w (cd_axis w hm),
      an_swap w ((rc_add_zero w am_refl).mpr (am_rev (am_trans be ej))),
      am_zero_right w (cd_axis w hd),am_move w am_zero_left (am_rev ko) am_refl am_refl,
      residue_refl w (rc_null am_refl) hq.1 hq.2.1⟩
  intro k l a b pa ih kl pb _ s j last lj
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pa p).1 am_refl)
  obtain ⟨i,v,prev,_⟩ := divisor_read_exists w ha na
  have be := am_one_right w (cd_axis w (count_read_counts w last.2).1)
  obtain ⟨u,pu,ue⟩ := op_recurrence w hp (rpow_succ pa kl pb) free be pb unit prev last
  obtain ⟨x,y,z,r,hx,mx,yl,dx,kr,zr⟩ := ih i v l prev kl
  have hv := (count_read_counts w prev.2).2.2
  obtain ⟨n,xv⟩ := (an_group w).reversible.toProbeSum.total x v
  have hn := count_add w hx hv xv
  obtain ⟨g,_,mv⟩ := cd_mul w hm hv
  obtain ⟨a',_,mn⟩ := cd_mul w hm hn
  have al := bezout_translate w yl (an_swap w (ag_distrib w xv mx mv mn))
    (ad_right w (an_group w) me mv am_one_left pu)
  have hl := rc_succ (rpow_count pa) kl
  obtain ⟨c,_,dv⟩ := cd_mul w hd hv
  obtain ⟨t,_,dl⟩ := cd_mul w hd hl
  obtain ⟨z',_,dn⟩ := cd_mul w hd hn
  obtain ⟨r',_,jl⟩ := cd_mul w (rc_succ hl lj) hl
  have vl := op_power_residue w hp pa prev hq.1 hq.2.1 pe kl
  have ct := residue_mul w hq.1 hq.2.1 (residue_refl w hd hq.1 hq.2.1) vl dv dl
  exact ⟨n,a',z',r',hn,mn,az_rotate w al lj ue,dn,aq_comm w jl (cd_axis w hl),
    residue_add w hq.1 hq.2.1 zr ct (ag_distrib w xv dx dv dn)
      (ad_right w (an_group w) (az_rotate w kl two lj) kr dl jl)⟩

#print axioms op_length_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
