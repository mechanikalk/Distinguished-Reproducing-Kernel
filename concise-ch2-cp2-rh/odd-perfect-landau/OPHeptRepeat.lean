import OPHeptDonorShort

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

/-- The multiplier t and the prime return length E may be
    different. A pure block of any other length must repeat. -/
theorem op_hept_repeat {E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (pt : CountPrime Q e o t) (ot : ¬ CountDvd Q e o d t)
    (pe' : CountPrime Q e o E)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (hq : CountPrime Q e o q) (qt : rpow_at Q e o q E u) (qe : CongruentCount Q e o r u e)
    (tq : am_mul Q e o t q v) (xv : CongruentCount Q e o r x v) (tx : CountDvd Q e o t x)
    (hz : CountPrime Q e o z) (zx : CountDvd Q e o z x) (tj : CountMultiplicity Q e o z x j)
    (je : IntrinsicSum Q j e h) (ht : ¬ SameRow Q h E) :
    CountPrime Q e o h ∧ ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p x ∧
      CountMultiplicity Q e o p x j ∧ ¬ SameRow Q z p := by
  obtain ⟨i,y,m,f',b,l,n,ti,zi,ym,free,power,base,_,bn⟩ := op_split_read w hz read
  obtain ⟨hm,_,hn⟩ := count_read_counts w base.2
  obtain ⟨hy,_,hb⟩ := count_read_counts w power.2
  have ba := cd_trans w (show CountDvd Q e o b s from ⟨n,hn,bn⟩) sa
  have na := cd_trans w (show CountDvd Q e o n s from ⟨b,hb,aq_comm w bn (cd_axis w hn)⟩) sa
  have full := rpow_move w zi am_refl (tally_unique w (hit_weight w z) ti tj) am_refl
  have nj := (multiplicity_support w hz tj).mp zx
  obtain ⟨hh,_,miss⟩ := op_pure_order w two hr rd pow hz full power nj ba je
  have backq : OPFreePeriod Q e o h r q := by
    refine ⟨E,u,?_,qt,qe⟩
    rintro ⟨p,hp,ph⟩
    have pe := (pe'.2.2.2 h p hh.1 hp ph).resolve_left hh.2.2.1
    exact ht (am_congr w (am_one_right w (cd_axis w hh.1)) ph am_refl (am_rev pe))
  have supply : ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p m ∧ CountMultiplicity Q e o p m j := by
    rcases op_length_rest w two hr rd pow base na je hh with found|back
    · exact found
    rcases hs_row_cases w z t with zt|diff
    · have rb := op_donor_power_hit w hr pow hz full power nj ba
      have hd := rc_succ (count_one w) two
      have pd : CountPrime Q e o d :=
        ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
          ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
          fun _ _ hx hy => factor_two w hx hy two⟩
      have diff : ¬ SameRow Q r d := fun eq => rd (cd_move w (cd_self w hr.1) am_refl eq)
      have ob : ¬ CountDvd Q e o d b := fun db =>
        (multiplicity_support w pd ((multiplicity_power w hr pow d).2 diff)).mp (cd_trans w db ba) am_refl
      exact (miss (op_quint_origin w two pt ot hr ob (rpow_move w full zt am_refl am_refl)
        power rb je hh hm ym hq tq xv backq back)).elim
    have no := (multiplicity_power w hz full t).2 diff
    have tm := (count_euclid w pt hy hm ym tx).resolve_left
      (fun ty => (multiplicity_support w pt no).mp ty am_refl)
    rcases op_repeat_mixed_base w two hr rd pow base na pt tm je hh with tj'|period
    · exact ⟨t,pt,tm,tj'⟩
    exact (miss (op_repeat_mixed_factor w hr hh hy hm ym xv
      (op_period_pair w hh hr.1 hr.2.1 tq period backq) back)).elim
  obtain ⟨p,hp,pm,tp⟩ := supply
  have diff : ¬ SameRow Q z p := fun eq => free (cd_move w pm (am_rev eq) am_refl)
  have missing := (multiplicity_power w hz full p).2 diff
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1
  exact ⟨hh,p,hp,cd_trans w pm ⟨y,hy,aq_comm w ym (cd_axis w hm)⟩,
    tally_product w missing tp ym zero,diff⟩

#print axioms op_hept_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
