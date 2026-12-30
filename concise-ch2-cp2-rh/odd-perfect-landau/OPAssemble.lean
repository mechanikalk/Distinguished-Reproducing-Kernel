import OPGapExponent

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

/-- To divide a target it suffices that each full prime power of
    the positive source divides that same target. -/
theorem op_assemble (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hs : rc_count Q e o s)
    (each : ∀ r k a, CountPrime Q e o r → CountDvd Q e o r m →
      CountMultiplicity Q e o r m k → rpow_at Q e o r k a → CountDvd Q e o a s) :
    CountDvd Q e o m s := by
  rcases hs_row_cases w s o with so|ns
  · exact cd_zero w hm so
  apply (multiplicity_order w hm nm hs ns).mpr
  intro r k j hr tk tj
  rcases hs_row_cases w k o with ko|nk
  · have oj := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1
    exact ⟨j,tally_output w (hit_weight w r) tj,(ag_rows w (am_rev ko) am_refl am_refl).mp oj⟩
  have rm := (multiplicity_support w hr tk).mpr nk
  obtain ⟨a,pow,_⟩ := (multiplicity_greatest w hr tk).1
  exact (multiplicity_power_test w hr tj pow).mp (each r k a hr rm tk pow)

/-- A prime in a square divides its root. Both copies therefore
    occur in the full power, so removing one still leaves the prime. -/
theorem op_square_power_pair (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m)
    (hr : CountPrime Q e o r) (rm : CountDvd Q e o r m)
    (tk : CountMultiplicity Q e o r m k) (pow : rpow_at Q e o r k a) :
    ∃ b, rc_count Q e o b ∧ am_mul Q e o r b a ∧ CountDvd Q e o r b := by
  have ry : CountDvd Q e o r y :=
    (count_euclid w hr hy hy yy rm).elim (fun hit => hit) (fun hit => hit)
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨x,_,rr⟩ := cd_mul w hr.1 hr.1
  have square := rpow_succ (rpow_one w (cd_axis w hr.1)) two rr
  have xm := op_pair_dvd w hr.1 hy ry ry rr yy
  have dk := (multiplicity_power_test w hr tk square).mp xm
  have ta := (multiplicity_power w hr pow r).1 am_refl
  obtain ⟨z,hz,xz⟩ := (multiplicity_power_test w hr ta square).mpr dk
  obtain ⟨b,hb,rz⟩ := cd_mul w hr.1 hz
  exact ⟨b,hb,op_reassociate w rr rz xz,⟨z,hz,rz⟩⟩

/-- If the remaining factor divides l, both it and the removed
    prime divide l. Their product divides the square of l. -/
theorem op_pair_square (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hl : rc_count Q e o l)
    (rb : am_mul Q e o r b a) (rdb : CountDvd Q e o r b)
    (bl : CountDvd Q e o b l) (ll : am_mul Q e o l l s) : CountDvd Q e o a s :=
  op_pair_dvd w hb hl (cd_trans w rdb bl) bl rb ll

/-- For a square source, one copy of each prime can be removed
    before testing the full powers against a common count l. -/
theorem op_assemble_square (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (nm : ¬ SameRow Q m o)
    (hl : rc_count Q e o l) (ll : am_mul Q e o l l s)
    (each : ∀ r k a b, CountPrime Q e o r → CountDvd Q e o r m →
      CountMultiplicity Q e o r m k → rpow_at Q e o r k a →
      rc_count Q e o b → am_mul Q e o r b a → CountDvd Q e o r b → CountDvd Q e o b l) :
    CountDvd Q e o m s := by
  apply op_assemble w (count_mul w hy hy yy) nm (count_mul w hl hl ll)
  intro r k a hr rm tk pow
  obtain ⟨b,hb,rb,rdb⟩ := op_square_power_pair w hy yy hr rm tk pow
  exact op_pair_square w hb hl rb rdb (each r k a b hr rm tk pow hb rb rdb) ll

#print axioms op_assemble
#print axioms op_square_power_pair
#print axioms op_pair_square
#print axioms op_assemble_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
