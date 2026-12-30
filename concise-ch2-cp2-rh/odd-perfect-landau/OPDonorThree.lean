import OPDonorThreeLength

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


/-- An even exponent whose reading is a multiple of three and
    divides three times a power of another odd prime must be two.
    The length-three reading already contains both primes, so the
    remaining factor is a power of p. -/
theorem op_donor_three_dvd (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p t)
    (hq : CountPrime Q e o q) (pow : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y c b) (dj : CountDvd Q e o d j)
    (pk : rpow_at Q e o p k x) (tx : am_mul Q e o t x a)
    (tb : CountDvd Q e o t b) (ba : CountDvd Q e o b a) : SameRow Q j d := by
  have ht := count_prime_three w two three
  have hx := (tally_input w ((multiplicity_power w hp pk p).1 am_refl)).1
  obtain ⟨m,jm⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨unit,tm⟩ := op_donor_three_class w two three hq pow power dj jm tb
  obtain ⟨r,hr,qq⟩ := cd_mul w hq.1 hq.1
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  obtain ⟨h,v,scan,_,hv,_⟩ := divisor_read_exists w hr (aq_live w qq hq.2.1 hq.2.1)
  have vt := op_power_residue w hq square scan ht.1 ht.2.1 unit three
  have tv := residue_dvd_transport w ht.1 (residue_symm vt) (cd_self w ht.1)
  have vb := op_length_dvd w hq square scan pow power three jm tm
  have pt : ¬ CountDvd Q e o p t := by
    rintro ⟨l,hl,pl⟩
    have le := (ht.2.2.2 p l hp.1 hl pl).resolve_left hp.2.2.1
    exact ne (am_rev (am_congr w pl (am_one_right w (cd_axis w hp.1)) am_refl le))
  have pv : CountDvd Q e o p v := by
    apply (cd_decide w hp.1 hv).resolve_right
    intro miss
    have div := (op_base_hits w hp pk ht.1 pt (aq_comm w tx (cd_axis w hx)) hv).mp
      ⟨cd_trans w vb ba,miss⟩
    have same := cd_antisymm w div tv
    obtain ⟨i,l,qi,prod,le⟩ := op_square_terms w two hq square scan am_refl
    have qd := am_move w prod am_refl am_refl (rc_injective w le three same)
    have ie := (factor_two w hq.1 (rc_succ hq.1 qi) two qd).resolve_left hq.2.2.1
    exact hq.2.1 (rc_injective w qi ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ie)
  obtain ⟨u,hu,ue⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have free : ¬ CountDvd Q e o p u := by
    rintro ⟨l,hl,pl⟩
    have qe := residue_symm (residue_add_multiple w (count_one w) hp.1 hp.2.1 hl pl (an_swap w ue))
    exact pt (residue_dvd_transport w hp.1 (op_power_residue w hq square scan hp.1 hp.2.1 qe three) pv)
  obtain ⟨g,hg,tg⟩ := tv
  obtain ⟨s,hs,vs⟩ := vb
  obtain ⟨z,hz,gs⟩ := cd_mul w hg hs
  have tz := op_reassociate w tg gs vs
  have zx := op_unscale w ht.2.1 hz tz tx ba
  have sx := cd_trans w (show CountDvd Q e o s z from ⟨g,hg,aq_comm w gs (cd_axis w hs)⟩) zx
  obtain ⟨i,pi⟩ := op_local_factor w hp pk hs sx
  exact op_donor_three_length w two hp odd hq hu ue free square scan pow power three jm tm pv pi vs

#print axioms op_donor_three_dvd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
