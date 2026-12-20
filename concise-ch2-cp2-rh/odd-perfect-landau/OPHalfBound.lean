import OPSquareCollision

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

/-- A positive power of a different odd prime lies below q when
    its square lies below (q+1)². Its predecessor is positive and
    its successor is even, so q divides neither neighbour. -/
theorem op_half_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (hz : CountPrime Q e o z) (oz : ¬ CountDvd Q e o d z) (diff : ¬ SameRow Q q z)
    (half : rpow_at Q e o z a u) (na : ¬ SameRow Q a o)
    (uu : am_mul Q e o u u y) (qe : IntrinsicSum Q q e s) (ss : am_mul Q e o s s t)
    (yt : Smaller Q e o y t) (ue : IntrinsicSum Q u e v) :
    (¬ CongruentCount Q e o q u e) ∧ ¬ CountDvd Q e o q v := by
  have one := count_one w
  have tally := (multiplicity_power w hz half z).1 am_refl
  obtain ⟨hu,nu⟩ := tally_input w tally
  have hs := rc_succ hq.1 qe
  have small : ¬ Within Q e o q u := by
    rintro ⟨b,hb,qb⟩
    rcases rc_cases hb with bo|⟨c,hc,ce⟩
    · have qu := cd_move w (cd_self w hq.1) am_refl ((rc_add_zero w bo).mp qb)
      have miss := (multiplicity_power w hz half q).2 (fun zq => diff (am_rev zq))
      exact (multiplicity_support w hq miss).mp qu am_refl
    have su : Within Q e o s u := ⟨c,hc,an_swap w (az_rotate w ce (an_swap w qe) (an_swap w qb))⟩
    obtain ⟨m,_,sm⟩ := cd_mul w hs hu
    exact read_no_back w yt (within_trans w (op_within_mul w hs su ss sm)
      (op_within_mul w hu su (aq_comm w sm (cd_axis w hu)) uu))
  constructor
  · intro unit
    obtain ⟨i,hi,ie⟩ := (rc_cases hu).resolve_left nu
    have ni : ¬ SameRow Q i o := fun io =>
      na (tally_unit w tally (am_rev ((rc_add_zero w io).mp (an_swap w ie))))
    have qi := residue_gap_dvd w hq.1 hi (an_swap w ie) (residue_symm unit)
    exact small (within_trans w (divisor_within w hq.1 ni qi) ⟨e,one,ie⟩)
  intro qv
  have hd := rc_succ one two
  have nd := roc_live w one two
  have vd := residue_add_right w hd nd (op_period_raise w hd nd (op_odd w two hz.1 oz) half)
    one ue two
  have dv := residue_dvd_transport w hd (residue_symm vd) (cd_self w hd)
  exact small ((odd_upper w ue (divisor_within w hq.1 (roc_live w hu ue) qv)).resolve_right
    (fun eq => odd (cd_move w dv am_refl (am_rev eq))))

#print axioms op_half_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
