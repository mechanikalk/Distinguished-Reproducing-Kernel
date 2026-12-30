import OPFiveException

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

variable {l' : X}

/-- A base of at least five bounds four copies of the prime
    reading strictly below five copies of the full power. -/
theorem op_five_large (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d l')
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hp : CountPrime Q e o p)
    (bp : SameRow Q b p) (hv : rc_count Q e o v) (fr : Within Q e o l' r)
    (fa : am_mul Q e o l' a c) (low : Within Q e o c v)
    (lp : am_mul Q e o l p z) : Smaller Q e o z v := by
  have hl := rc_succ (rc_succ (rc_succ (count_one w) two) three) four
  have lb := am_move w lp am_refl (am_rev bp) am_refl
  have zc := op_scan_ceiling w hr pow power hl (bezout_translate w two four five) fr lb fa
  exact (op_bound w hv (count_mul w hl hp.1 lp)).resolve_left fun vz =>
    read_no_back w zc (within_trans w low vz)

#print axioms op_five_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
