import OPGridPeakCover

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

/-- The endpoint used for the factorial witness is also
    the endpoint in the prime comparison. -/
theorem op_grid_peak {R B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g f')
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r)
    (rf : am_mul Q e o r f' m)
    (lm : am_mul Q e o l m R) (tr : am_mul Q e o t R s) (ts : am_mul Q e o t s b)
    (bh : IntrinsicSum Q b e h) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (dk : am_mul Q e o d k i) (fact : OPFact Q e o i B)
    (ha : OPSilent Q e o a) (ab : CountDvd Q e o a B) (hu : am_mul Q e o h k u)
    (cube : rpow_at Q e o a t v) (du : rpow_at Q e o d u p) (pv : Within Q e o p v) :
    ∃ j x a n p u v, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
      rc_count Q e o k ∧ am_mul Q e o f' j x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
      CountPrime Q e o p ∧ CountDvd Q e o p n ∧ am_mul Q e o f' k u ∧
      am_mul Q e o r u v ∧ Smaller Q e o v p := by
  have hf := count_mul w (rc_succ (count_one w) two) hg dg
  have nf := aq_live w dg (roc_live w (count_one w) two) ng
  have cover := op_grid_peak_select w two three four (count_mul w hr hf rf) (aq_live w rf nr nf)
    lm tr ts bh hk nk dk fact ha ab hu cube du pv
  exact op_grid_peak_cover w two three hg ng dg hr nr dr rf cover

#print axioms op_grid_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
