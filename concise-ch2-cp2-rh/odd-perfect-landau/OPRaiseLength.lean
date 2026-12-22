import OPRaiseTurn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- A reading dividing F times a power of r and containing F
    has length E or F. The shorter power already exceeds F,
    forcing r into the reading in both cases. -/
theorem op_raise_length {E F D' S J P' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hE : CountPrime Q e o E) (hF : CountPrime Q e o F)
    (de : IntrinsicSum Q D' e E) (ee : IntrinsicSum Q E E S) (sf : IntrinsicSum Q S e F)
    (tp : rpow_at Q e o t D' P') (fp : Smaller Q e o F P')
    (hr : CountPrime Q e o r) (dr : ¬ CountDvd Q e o d r)
    (rt : ¬ SameRow Q r F) (miss : ¬ CountDvd Q e o r E)
    (pow : rpow_at Q e o r k a) (ta : am_mul Q e o F a u)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q) (qt : ¬ SameRow Q q F)
    (full : rpow_at Q e o q J y) (scan : DivisorRead Q e o y i z)
    (dj : CountDvd Q e o d J) (tz : CountDvd Q e o F z) (zu : CountDvd Q e o z u) :
    (SameRow Q J D' ∨ SameRow Q J S) ∧ CountDvd Q e o r z := by
  have one := count_one w
  have ht := rc_succ (rc_succ one two) three
  have hS := count_add w hE.1 hE.1 ee
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,five⟩ := plus t d
  have tq := (op_odd_prime_gap w two three five hq oq).1
  have hit : ∀ m x h b, rpow_at Q e o q m x → DivisorRead Q e o x h b →
      Within Q e o D' m → CountDvd Q e o b u → CountDvd Q e o r b := by
    intro m x h b qx read dm bu
    have hb := (count_read_counts w read.2).2.2
    refine (cd_decide w hr.1 hb).resolve_right fun free => ?_
    have rf := op_distinct_free w hF hr (fun eq => rt (am_rev eq))
    have ha := op_period_power_count w hr.1 pow
    have bf := (op_base_hits w hr pow hF.1 rf (aq_comm w ta (cd_axis w ha)) hb).mp ⟨bu,free⟩
    have px := op_cap_envelope_power w ht hq.1 hq.2.1 tp qx tq dm
    exact read_no_back w fp (within_trans w px
      (within_trans w (op_sum_bound w read) (divisor_within w hb hF.2.1 bf)))
  obtain ⟨m,jm⟩ := plus J e
  obtain ⟨x,_,small,_⟩ := rpow_total w (cd_axis w hq.1) (rpow_count tp)
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq small q).1 am_refl)
  obtain ⟨h,b,short,_⟩ := divisor_read_exists w hx nx
  rcases op_raise_turn w two hE hF de ee sf hq qt full scan dj tz jm small short
      with ⟨unit,fm⟩|⟨em,fb⟩
  · have js := op_donor_prime_length w two hS sf hF hr dr rt hq unit full scan jm fm pow ta zu
    have ds : Within Q e o D' S := within_trans w ⟨e,one,de⟩ ⟨E,hE.1,ee⟩
    have dj' : Within Q e o D' J :=
      within_trans w ds ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev js)⟩
    exact ⟨.inr js,hit J y i z full scan dj' zu⟩
  have bz := op_length_dvd w hq small short full scan de jm em
  have rb := hit D' x h b small short ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
    (cd_trans w bz zu)
  refine ⟨.inl ?_,cd_trans w rb bz⟩
  obtain ⟨c,hc,ce⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have free : ¬ CountDvd Q e o r c := by
    rintro ⟨g,hg,rg⟩
    have qe := residue_symm (residue_add_multiple w one hr.1 hr.2.1 hg rg (an_swap w ce))
    exact miss (residue_dvd_transport w hr.1 (op_power_residue w hq small short hr.1 hr.2.1 qe de) rb)
  obtain ⟨g,hg,tg⟩ := fb
  obtain ⟨s,hs,bs⟩ := bz
  obtain ⟨n,hn,gs⟩ := cd_mul w hg hs
  have na := op_unscale w hF.2.1 hn (op_reassociate w tg gs bs) ta zu
  have sa := cd_trans w (show CountDvd Q e o s n from ⟨g,hg,aq_comm w gs (cd_axis w hs)⟩) na
  obtain ⟨j,rj⟩ := op_local_factor w hr pow hs sa
  exact op_donor_three_length w two hr dr hq hc ce free small short full scan de jm em rb rj bs

#print axioms op_raise_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
