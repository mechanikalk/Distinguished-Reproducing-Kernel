import OPStridePeak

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

/-- Any positive proposed common multiple below a misses an actual
    prime power on at least one return of the initial even scan. -/
theorem op_silent_peak (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hk : rc_count Q e o k) (dk : am_mul Q e o d k m)
    (fact : OPFact Q e o m b) (ha : OPSilent Q e o a) (ab : CountDvd Q e o a b)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ya : Smaller Q e o y a) :
    ∃ j x g n p i h, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
      am_mul Q e o d j x ∧ am_mul Q e o x x g ∧ IntrinsicSum Q g e n ∧
      CountPrime Q e o p ∧ rpow_at Q e o p i h ∧ CountDvd Q e o h n ∧ ¬ CountDvd Q e o h y := by
  exact op_stride_peak w two (count_one w) (am_one_live w)
    (am_one_right w (cd_axis w (rc_succ (count_one w) two))) hk dk fact ha ab hy ny ya

#print axioms op_silent_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
