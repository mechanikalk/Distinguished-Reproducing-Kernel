import OPLiftFace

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


/-- At a prime length g dividing the full length, the unit class of q
    modulo g forces the shorter reading to contain g and exceed it.
    If the full reading divides g times a power of a distinct odd
    prime p, the shorter reading already contains p. The two lengths
    then agree by the return order and the size comparison. -/
theorem op_donor_prime_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e g)
    (hg : CountPrime Q e o g) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p g)
    (hq : CountPrime Q e o q) (unit : CongruentCount Q e o g q e)
    (pow : rpow_at Q e o q j y) (power : DivisorRead Q e o y c b)
    (jm : IntrinsicSum Q j e m) (gm : CountDvd Q e o g m)
    (pk : rpow_at Q e o p k x) (gx : am_mul Q e o g x a)
    (ba : CountDvd Q e o b a) : SameRow Q j l := by
  have hx := (tally_input w ((multiplicity_power w hp pk p).1 am_refl)).1
  obtain ⟨r,_,short,_⟩ := rpow_total w (cd_axis w hq.1) hl
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w hq short q).1 am_refl)
  obtain ⟨h,v,scan,_,hv,_⟩ := divisor_read_exists w hr nr
  have vg := op_power_residue w hq short scan hg.1 hg.2.1 unit le
  have gv := residue_dvd_transport w hg.1 (residue_symm vg) (cd_self w hg.1)
  have vb := op_length_dvd w hq short scan pow power le jm gm
  obtain ⟨u,hu,ue⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have pg : ¬ CountDvd Q e o p g := by
    rintro ⟨i,hi,pi⟩
    have ie := (hg.2.2.2 p i hp.1 hi pi).resolve_left hp.2.2.1
    exact ne (am_rev (am_congr w pi (am_one_right w (cd_axis w hp.1)) am_refl ie))
  have pv : CountDvd Q e o p v := by
    apply (cd_decide w hp.1 hv).resolve_right
    intro miss
    have div := (op_base_hits w hp pk hg.1 pg (aq_comm w gx (cd_axis w hx)) hv).mp
      ⟨cd_trans w vb ba,miss⟩
    have nu : ¬ SameRow Q u o := fun uo => hq.2.2.1 (am_rev ((rc_add_zero w uo).mp (an_swap w ue)))
    have gu := residue_gap_dvd w hg.1 hu (an_swap w ue) (residue_symm unit)
    obtain ⟨i,_,qr⟩ := cd_mul w hq.1 hr
    obtain ⟨n,_,uv⟩ := cd_mul w hu hv
    have en := an_swap w (op_geometric w hq short scan ue qr uv)
    exact hg.2.2.1 (op_donor_three_bound w hg hu nu gu (an_swap w ue)
      (rpow_succ short le qr) hg.2.1 uv en (divisor_within w hv hg.2.1 div))
  have free : ¬ CountDvd Q e o p u := by
    rintro ⟨i,hi,pi⟩
    have qe := residue_symm (residue_add_multiple w (count_one w) hp.1 hp.2.1 hi pi (an_swap w ue))
    exact pg (residue_dvd_transport w hp.1 (op_power_residue w hq short scan hp.1 hp.2.1 qe le) pv)
  obtain ⟨t,ht,gt⟩ := gv
  obtain ⟨s,hs,vs⟩ := vb
  obtain ⟨z,hz,ts⟩ := cd_mul w ht hs
  have zx := op_unscale w hg.2.1 hz (op_reassociate w gt ts vs) gx ba
  have sx := cd_trans w (show CountDvd Q e o s z from ⟨t,ht,aq_comm w ts (cd_axis w hs)⟩) zx
  obtain ⟨i,pi⟩ := op_local_factor w hp pk hs sx
  exact op_donor_three_length w two hp odd hq hu ue free short scan pow power le jm gm pv pi vs

/-- If j is even and 5 divides σ(q^j) which divides 5p^k,
    the scan stops at the fourth power. -/
theorem op_donor_five_dvd (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (ne : ¬ SameRow Q p g)
    (hq : CountPrime Q e o q) (pow : rpow_at Q e o q j y)
    (power : DivisorRead Q e o y c b) (dj : CountDvd Q e o d j)
    (pk : rpow_at Q e o p k x) (gx : am_mul Q e o g x a)
    (gb : CountDvd Q e o g b) (ba : CountDvd Q e o b a) : SameRow Q j l := by
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  have hg := op_five_prime w two three four five
  obtain ⟨m,jm⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨unit,gm⟩ := op_five_hit w two three four five hq hg pow power jm dj gb
  exact op_donor_prime_length w two hl five hg hp odd ne hq unit pow power jm gm pk gx ba

#print axioms op_donor_prime_length
#print axioms op_donor_five_dvd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
