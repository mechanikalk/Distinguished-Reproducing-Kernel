import OPThirdLength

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

/-- The full power at three supplies r and excludes r=3.
    A hit on a prime square reading then puts r in the unit
    class modulo three, forcing r above nine. -/
theorem op_third_large (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (tt : am_mul Q e o t t n) (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o x c s)
    (sa : CountDvd Q e o s a) (tx : CountDvd Q e o t x) (odd : ¬ CountDvd Q e o d x)
    (hq : CountPrime Q e o q) (qq : am_mul Q e o q q y)
    (scan : DivisorRead Q e o y i b) (rb : CountDvd Q e o r b) : Smaller Q e o n r := by
  have ht := count_prime_three w two three
  obtain ⟨j,v,_,h,u,_,l,tj,full,_,_,power,base,miss,ul⟩ := op_split_read w ht read
  have nj := (multiplicity_support w ht tj).mp tx
  have ua := cd_trans w (show CountDvd Q e o u s from ⟨l,(count_read_counts w base.2).2.2,ul⟩) sa
  have ru := op_donor_power_hit w hr pow ht full power nj ua
  have rt : ¬ SameRow Q r t := fun eq => miss (cd_move w ru eq am_refl)
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  have re := op_period_prime_class w ht hr hq square scan three rb rt
  exact op_third_length w two three tt hr rd pow (fun dt => odd (cd_trans w dt tx))
    full power nj ua re

#print axioms op_third_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
