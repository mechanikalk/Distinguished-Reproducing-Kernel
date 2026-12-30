import OPTriRepeatOrigin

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

/-- In a pure reading of 9v with v³ returning to one, each
    length other than three occurs at two distinct bases. -/
theorem op_tri_repeat {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (tt : am_mul Q e o t t N) (hv : rc_count Q e o v) (tv : am_mul Q e o N v x)
    (cube : rpow_at Q e o v t u) (ue : CongruentCount Q e o r u e)
    (hz : CountPrime Q e o z) (zx : CountDvd Q e o z x) (tj : CountMultiplicity Q e o z x j)
    (je : IntrinsicSum Q j e h) (ht : ¬ SameRow Q h t) :
    CountPrime Q e o h ∧ ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p x ∧
      CountMultiplicity Q e o p x j ∧ ¬ SameRow Q z p := by
  have pt := count_prime_three w two three
  obtain ⟨i,y,m,f',b,l,n,ti,zi,ym,free,power,base,_,bn⟩ := op_split_read w hz read
  obtain ⟨hm,_,hn⟩ := count_read_counts w base.2
  obtain ⟨hy,_,hb⟩ := count_read_counts w power.2
  have ba := cd_trans w (show CountDvd Q e o b s from ⟨n,hn,bn⟩) sa
  have na := cd_trans w (show CountDvd Q e o n s from ⟨b,hb,aq_comm w bn (cd_axis w hn)⟩) sa
  have full := rpow_move w zi am_refl (tally_unique w (hit_weight w z) ti tj) am_refl
  have nj := (multiplicity_support w hz tj).mp zx
  obtain ⟨hh,_,miss⟩ := op_pure_order w two hr rd pow hz full power nj ba je
  have no := op_distinct_free w pt hh (fun eq => ht (am_rev eq))
  have backv : OPFreePeriod Q e o h r v := ⟨t,u,no,cube,ue⟩
  have supply : ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p m ∧ CountMultiplicity Q e o p m j := by
    rcases op_length_rest w two hr rd pow base na je hh with found|back
    · exact found
    rcases hs_row_cases w z t with zt|diff
    · have rb := op_donor_power_hit w hr pow hz full power nj ba
      exact (miss (op_tri_origin w two three hr hh no tt hv tv
        (rpow_move w full zt am_refl am_refl) power rb je hm ym backv back)).elim
    have tx : CountDvd Q e o t x := cd_trans w (show CountDvd Q e o t N from
      ⟨t,pt.1,tt⟩) ⟨v,hv,tv⟩
    have zero := (multiplicity_power w hz full t).2 diff
    have tm := (count_euclid w pt hy hm ym tx).resolve_left
      (fun ty => (multiplicity_support w pt zero).mp ty am_refl)
    rcases op_repeat_mixed_base w two hr rd pow base na pt tm je hh with tj'|period
    · exact ⟨t,pt,tm,tj'⟩
    have backN := op_period_pair w hh hr.1 hr.2.1 tt period period
    have backx := op_period_pair w hh hr.1 hr.2.1 tv backN backv
    exact (miss (op_mixed_free_div w hh hr.1 hr.2.1 hy
      (aq_comm w ym (cd_axis w hm)) back backx)).elim
  obtain ⟨p,hp,pm,tp⟩ := supply
  have diff : ¬ SameRow Q z p := fun eq => free (cd_move w pm (am_rev eq) am_refl)
  have missing := (multiplicity_power w hz full p).2 diff
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1
  exact ⟨hh,p,hp,cd_trans w pm ⟨y,hy,aq_comm w ym (cd_axis w hm)⟩,
    tally_product w missing tp ym zero,diff⟩

#print axioms op_tri_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
