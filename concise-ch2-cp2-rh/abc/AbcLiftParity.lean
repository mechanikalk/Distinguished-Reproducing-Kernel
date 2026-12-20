import AbcParcelLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h d l p m : X}

/-- Division by two leaves a zero or unit row. The unit remainder
    is equivalent to the absence of a factor two. -/
theorem abc_lift_parity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (hd : rc_count Q e o d) :
    (¬ CountDvd Q e o h d) ↔
      ∃ i t, rc_count Q e o i ∧ IntrinsicSum Q i i t ∧ IntrinsicSum Q t e d := by
  have ph := abc_leg_two_prime w two
  constructor
  · intro odd
    obtain ⟨i,r,hi,hr,rh,t,hi',tr⟩ := residue_exists w hd ph.1 ph.2.1
    obtain ⟨u,hu,ru⟩ := abc_radix_previous w two rh
    rcases count_partition w hr hu ru with ⟨ro,_⟩|⟨re,_⟩
    · exact (odd ⟨i,hi,am_move w hi' am_refl am_refl ((rc_add_zero w ro).mp tr)⟩).elim
    exact ⟨i,t,hi,(ri_double w two).mp hi',(ag_rows w am_refl re am_refl).mp tr⟩
  rintro ⟨i,t,hi,ii,te⟩ dh
  obtain ⟨x,hx,hx'⟩ :=
    cd_diff w ph.1 (count_one w) ⟨i,hi,(ri_double w two).mpr ii⟩ dh te
  exact ph.2.2.1 (factor_one w ph.1 hx hx').1

/-- A nonunit odd divisor d of the predecessor l of a prime rules
    out the prime two. Then l is even, so l/d supplies a second factor. -/
theorem abc_lift_twice (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (hd : rc_count Q e o d)
    (odd : ¬ CountDvd Q e o h d) (hl : rc_count Q e o l)
    (hp : CountPrime Q e o p) (lp : IntrinsicSum Q l e p)
    (dl : CountDvd Q e o d l) (ne : ¬ SameRow Q d e)
    (dd : IntrinsicSum Q d d m) : Within Q e o m l := by
  have ph := abc_leg_two_prime w two
  obtain ⟨k,hk,dk⟩ := dl
  have nl : ¬ SameRow Q l o := fun lo =>
    hp.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w lp)))
  have even : CountDvd Q e o h l := by
    refine (cd_decide w ph.1 hl).resolve_right ?_
    intro miss
    obtain ⟨i,t,hi,ii,te⟩ := (abc_lift_parity w two hl).mp miss
    have hp' := cd_add w (show CountDvd Q e o h t from ⟨i,hi,(ri_double w two).mpr ii⟩)
      (cd_self w ph.1) (az_rotate w te two lp)
    have le := rc_injective w lp two (abc_prime_equal w hp ph hp')
    exact ne (factor_one w hd hk (am_move w dk am_refl am_refl le)).1
  obtain ⟨x,hx,hk'⟩ := (count_euclid w ph hd hk dk even).resolve_left odd
  have dh := aq_comm w ((ri_double w two).mpr dd) (cd_axis w hd)
  exact divisor_within w (count_add w hd hd dd) nl ⟨x,hx,am_compose w dh hk' dk⟩

#print axioms abc_lift_parity
#print axioms abc_lift_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
