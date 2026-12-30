import OPTriShort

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

/-- At a multiple of a prime length t, the short reading already
    uses both primes of the prescribed product. Thus the longer
    reading has the same length, even with any power of t available. -/
theorem op_tri_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : CountPrime Q e o t)
    (ot : ¬ CountDvd Q e o d t) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r) (ne : ¬ SameRow Q r t)
    (hq : CountPrime Q e o q) (unit : CongruentCount Q e o t q e)
    (pow : rpow_at Q e o q j y) (scan : DivisorRead Q e o y c b)
    (jn : IntrinsicSum Q j e n) (tn : CountDvd Q e o t n)
    (tm : rpow_at Q e o t m g) (rk : rpow_at Q e o r k a)
    (ga : am_mul Q e o g a u) (bu : CountDvd Q e o b u) : SameRow Q j l := by
  obtain ⟨x,_,short,_⟩ := rpow_total w (cd_axis w hq.1) hl
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hq short q).1 am_refl)
  obtain ⟨h,v,left,_⟩ := divisor_read_exists w hx nx
  have vb := op_length_dvd w hq short left pow scan le jn tn
  obtain ⟨i,z,ri,_,tz,rv,_⟩ := op_tri_short w two ht ot le hr ne hq unit short left
    tm rk ga (cd_trans w vb bu)
  have tv : CountDvd Q e o t v := ⟨z,op_period_power_count w hr.1 ri,tz⟩
  apply op_tri_length w two ht hq short left pow scan le jn tn tv
  intro p hp pb
  have hg := op_period_power_count w ht.1 tm
  have ha := op_period_power_count w hr.1 rk
  rcases count_euclid w hp hg ha ga (cd_trans w pb bu) with pg|pa
  · have tp := (hs_row_cases w t p).resolve_right fun diff =>
      (multiplicity_support w hp ((multiplicity_power w ht tm p).2 diff)).mp pg am_refl
    exact ⟨fun dp => ot (cd_move w dp am_refl (am_rev tp)),cd_move w tv tp am_refl⟩
  have rp := (hs_row_cases w r p).resolve_right fun diff =>
    (multiplicity_support w hp ((multiplicity_power w hr rk p).2 diff)).mp pa am_refl
  exact ⟨fun dp => odd (cd_move w dp am_refl (am_rev rp)),cd_move w rv rp am_refl⟩

/-- Every full even power supplying three to a product of powers
    of three and r is a square. It supplies exactly one three
    and at least one r. -/
theorem op_tri_donor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r) (ne : ¬ SameRow Q r t)
    (hq : CountPrime Q e o q) (pow : rpow_at Q e o q j y)
    (scan : DivisorRead Q e o y c b) (dj : CountDvd Q e o d j)
    (tm : rpow_at Q e o t m g) (rk : rpow_at Q e o r k a)
    (ga : am_mul Q e o g a u) (tb : CountDvd Q e o t b) (bu : CountDvd Q e o b u) :
    SameRow Q j d ∧ CongruentCount Q e o t q e ∧ ∃ i z, rpow_at Q e o r i z ∧
      (¬ SameRow Q i o) ∧ am_mul Q e o t z b ∧ CountDvd Q e o r b ∧
      (¬ CountDvd Q e o t z) := by
  have ht := count_prime_three w two three
  have ot : ¬ CountDvd Q e o d t := by
    intro dt
    have one := count_one w
    have hd := rc_succ one two
    obtain ⟨i,hi,di⟩ := cd_diff w hd one (cd_self w hd) dt three
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hi di).1)
  obtain ⟨n,jn⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨unit,tn⟩ := op_donor_three_class w two three hq pow scan dj jn tb
  have jd := op_tri_prime w two ht ot (rc_succ (count_one w) two) three
    hr odd ne hq unit pow scan jn tn tm rk ga bu
  exact ⟨jd,unit,op_tri_short w two ht ot three hr ne hq unit
    (rpow_move w pow am_refl jd am_refl) scan tm rk ga bu⟩

#print axioms op_tri_prime
#print axioms op_tri_donor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
