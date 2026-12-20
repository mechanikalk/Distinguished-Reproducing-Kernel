import OPDonorSharp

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

/-- A prime dividing a power reading in the unit class supplies
    exactly one factor at its own length. The remaining factor is
    nontrivial, so the full reading cannot divide a pure power. -/
theorem op_donor_unit_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d) (pow : rpow_at Q e o r k a)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j y) (scan : DivisorRead Q e o y h b)
    (jn : IntrinsicSum Q j e n) (unit : CongruentCount Q e o r q e)
    (rn : CountDvd Q e o r n) (ba : CountDvd Q e o b a) : False := by
  have one := count_one w
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hq.1) hl
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq short q).1 am_refl)
  obtain ⟨i,s,read,_,hs,_⟩ := divisor_read_exists w hx nx
  have sa := cd_trans w (op_length_dvd w hq short read full scan le jn rn) ba
  obtain ⟨v,hv,rv,free⟩ := op_length_cofactor w two hq hr rd unit short read le
  have va := cd_trans w (show CountDvd Q e o v s from ⟨r,hr.1,aq_comm w rv (cd_axis w hv)⟩) sa
  have re : ¬ CountDvd Q e o r e := by
    rintro ⟨z,hz,rz⟩
    exact hr.2.2.1 (factor_one w hr.1 hz rz).1
  have ha := (tally_input w ((multiplicity_power w hr pow r).1 am_refl)).1
  obtain ⟨z,hz,vz⟩ := (op_base_hits w hr pow one re (am_one_right w (cd_axis w ha)) hv).mp ⟨va,free⟩
  have sr := am_congr w rv (am_one_right w (cd_axis w hr.1)) am_refl (factor_one w hv hz vz).1
  obtain ⟨u,hu,ue⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have nu : ¬ SameRow Q u o := fun uo => hq.2.2.1 (am_rev ((rc_add_zero w uo).mp (an_swap w ue)))
  have ru := residue_gap_dvd w hr.1 hu (an_swap w ue) (residue_symm unit)
  obtain ⟨p,_,qx⟩ := cd_mul w hq.1 hx
  obtain ⟨g,_,us⟩ := cd_mul w hu hs
  have eg := an_swap w (op_geometric w hq short read ue qx us)
  exact hr.2.2.1 (op_donor_three_bound w hr hu nu ru (an_swap w ue)
    (rpow_succ short le qx) hr.2.1 us eg ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr sr⟩)

/-- A nonunit odd endpoint with a pure odd prime power reading
    has a donor of even exponent outside the unit class. -/
theorem op_donor_outside (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d) (pow : rpow_at Q e o r k a)
    (read : DivisorRead Q e o m c a) (odd : ¬ CountDvd Q e o d m) (ne : ¬ SameRow Q m e) :
    ∃ q j y h b n, CountPrime Q e o q ∧ rpow_at Q e o q j y ∧ DivisorRead Q e o y h b ∧
      IntrinsicSum Q j e n ∧ CountDvd Q e o d j ∧ CountDvd Q e o r b ∧
      ¬ (CongruentCount Q e o r q e ∧ CountDvd Q e o r n) := by
  have one := count_one w
  have hd := rc_succ one two
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ae := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
    obtain ⟨x,hx,xe⟩ := (rc_cases (count_read_counts w read.2).1).resolve_left read.1
    exact ne (count_bound_antisymm w
      (within_trans w (op_sum_bound w read) ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ae⟩)
      ⟨x,hx,an_swap w xe⟩)
  have ra := (multiplicity_support w hr ((multiplicity_power w hr pow r).1 am_refl)).mpr nk
  obtain ⟨q,j,y,h,b,hq,_,_,tj,full,scan,rb⟩ := op_donor w read hr ra
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have diff : ¬ SameRow Q r d := fun eq => rd (cd_move w (cd_self w hr.1) am_refl eq)
  have oa : ¬ CountDvd Q e o d a := fun da =>
    (multiplicity_support w pd ((multiplicity_power w hr pow d).2 diff)).mp da am_refl
  have dj := (cd_decide w hd (rpow_count full)).resolve_right
    (fun miss => oa (op_supplies w two read odd hq tj miss))
  obtain ⟨n,jn⟩ := (an_group w).reversible.toProbeSum.total j e
  have ba := op_donor_return w read hq tj full scan (cd_self w (count_read_counts w scan.2).2.2)
  exact ⟨q,j,y,h,b,n,hq,full,scan,jn,dj,rb,fun hit =>
    op_donor_unit_miss w two hl le hr rd pow hq full scan jn hit.1 hit.2 ba⟩

/-- At three and five, each hit at an even exponent forces the
    very unit class and length excluded by the pure power reading. -/
theorem op_donor_small (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (read : DivisorRead Q e o m c a) (odd : ¬ CountDvd Q e o d m) (ne : ¬ SameRow Q m e) :
    (¬ SameRow Q r t) ∧ ¬ SameRow Q r g := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := count_prime_three w two three
  have td : ¬ CountDvd Q e o t d := fun div =>
    read_no_back w ⟨e,one,am_one_live w,three⟩ (divisor_within w ht.1 (roc_live w one two) div)
  constructor
  · intro rt
    obtain ⟨q,j,y,h,b,n,hq,full,scan,jn,dj,tb,out⟩ :=
      op_donor_outside w two hd three ht td (rpow_move w pow rt am_refl am_refl) read odd ne
    exact out (op_donor_three_class w two three hq full scan dj jn tb)
  intro rg
  have hl := rc_succ ht.1 four
  have lr := (ag_rows w am_refl am_refl (am_rev rg)).mp five
  have rd : ¬ CountDvd Q e o r d := fun div =>
    read_no_back w ⟨e,one,am_one_live w,three⟩ (within_trans w
      (show Within Q e o t r from within_trans w ⟨e,one,four⟩ ⟨e,one,lr⟩)
      (divisor_within w hr.1 (roc_live w one two) div))
  obtain ⟨q,j,y,h,b,n,hq,full,scan,jn,dj,rb,out⟩ :=
    op_donor_outside w two hl lr hr rd pow read odd ne
  exact out (op_five_hit w two three four lr hq hr full scan jn dj rb)

#print axioms op_donor_unit_miss
#print axioms op_donor_outside
#print axioms op_donor_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
