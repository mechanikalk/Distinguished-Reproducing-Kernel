import OPThirdCarry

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

/-- The reading of a positive power of three divides a power of r.
    If the length is three then the reading itself equals r. At any
    other length the two distinct primes three and the length both
    divide the predecessor of r. Either way r exceeds nine. -/
theorem op_third_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (tt : am_mul Q e o t t n) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (ot : ¬ CountDvd Q e o d t)
    (full : rpow_at Q e o t j y) (scan : DivisorRead Q e o y i b)
    (nj : ¬ SameRow Q j o) (ba : CountDvd Q e o b a)
    (re : CongruentCount Q e o t r e) : Smaller Q e o n r := by
  have ht := count_prime_three w two three
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,je⟩ := plus j e
  rcases hs_row_cases w h t with same|diff
  · have jd := rc_injective w je three same
    have ty := (rpow_step w (rpow_one w (cd_axis w ht.1))
      ((ag_rows w am_refl am_refl (am_rev jd)).mp two)).mp full
    obtain ⟨l,rl⟩ := op_local_factor w hr pow (count_read_counts w scan.2).2.2 ba
    have br := (hs_row_cases w b r).resolve_right (fun ne =>
      op_third_miss w two hr ht ty scan rl ne re)
    obtain ⟨g,hg,ng,yg⟩ := (op_repeated_scan w ht full scan).1 nj
    exact ⟨g,hg,ng,(ag_rows w (am_congr w ty tt am_refl am_refl) am_refl br).mp yg⟩
  have hh := op_pure_length w two hr rd pow ht full scan nj ba je
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have ne : ¬ SameRow Q r d := fun eq => rd (cd_move w (cd_self w hr.1) am_refl eq)
  have oa : ¬ CountDvd Q e o d a := fun da =>
    (multiplicity_support w pd ((multiplicity_power w hr pow d).2 ne)).mp da am_refl
  have bh := op_power_residue w ht full scan hd nd (op_odd w two ht.1 ot) je
  have oh : ¬ CountDvd Q e o d h := fun dh =>
    oa (cd_trans w (residue_dvd_transport w hd (residue_symm bh) dh) ba)
  obtain ⟨f',five⟩ := plus t d
  have th := (op_odd_prime_gap w two three five hh oh).1
  have rb := op_donor_power_hit w hr pow ht full scan nj ba
  have rh : ¬ SameRow Q r h := fun eq =>
    op_donor_length_free w two hr rd pow ht full scan je ba (cd_move w (cd_self w hr.1) am_refl eq)
  have unit := op_period_prime_class w hh hr ht full scan je rb rh
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨v,hv,tv⟩ := residue_gap_dvd w ht.1 hl (an_swap w le) (residue_symm re)
  have hit := residue_gap_dvd w hh.1 hl (an_swap w le) (residue_symm unit)
  have miss : ¬ CountDvd Q e o h t := by
    rintro ⟨u,hu,hu'⟩
    have ue := (ht.2.2.2 h u hh.1 hu hu').resolve_left hh.2.2.1
    exact diff (am_rev (am_congr w hu' (am_one_right w (cd_axis w hh.1)) am_refl ue))
  obtain ⟨u,hu,hu'⟩ := (count_euclid w hh ht.1 hv tv hit).resolve_left miss
  obtain ⟨m,hm,tm⟩ := cd_mul w ht.1 hh.1
  exact pairing_below w le (within_trans w (op_within_mul w ht.1 th tt tm)
    (divisor_within w hm nl ⟨u,hu,am_compose w tm hu' tv⟩))

#print axioms op_third_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
