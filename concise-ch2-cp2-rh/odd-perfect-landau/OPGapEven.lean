import OPGapSplit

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

/-- At an even input every divisor of the norm is odd.
    Its distance from the input is odd, so the multiplier of
    that divisor in the distance norm is even. -/
theorem op_gap_even (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hp : rc_count Q e o p) (pb : CountDvd Q e o p b)
    (hr : rc_count Q e o r) (pr : IntrinsicSum Q p r x)
    (rr : am_mul Q e o r r c) (ce : IntrinsicSum Q c e s)
    (hg : rc_count Q e o g) (pg : am_mul Q e o p g s) :
    ∃ t, rc_count Q e o t ∧ IntrinsicSum Q t t g := by
  have hd := rc_succ (count_one w) two
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have op' : ¬ CountDvd Q e o d p := by
    intro dp
    obtain ⟨i,hi,di⟩ := cd_diff w hd (count_one w)
      (cd_trans w dx ⟨x,hx,xx⟩) (cd_trans w dp pb) ae
    exact pd.2.2.1 (factor_one w hd hi di).1
  have miss : ¬ CountDvd Q e o d r := fun dr => op' (cd_diff w hd hp dr dx (an_swap w pr))
  have ds := (op_square_odd w two hr miss rr ce).1
  obtain ⟨t,ht,dt⟩ := (count_euclid w pd hp hg pg ds).resolve_left op'
  exact ⟨t,ht,(ri_double w two).mp dt⟩

#print axioms op_gap_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
