import OPMissingDouble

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

/-- A nonunit numerator forces a positive gap. A zero gap would
    identify the double, the divisor sum and the entire gcd. -/
theorem op_reduced_gap (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pa : CountDvd Q e o p a)
    (free : ¬ CountDvd Q e o p z) (hv : rc_count Q e o v)
    (av : am_mul Q e o a v u) (ug : IntrinsicSum Q u g z)
    (pg : am_mul Q e o p g x) (xv : IntrinsicSum Q x v z) : ¬ SameRow Q g o := by
  intro go
  have xo := (am_zero w pg).mpr (.inr go)
  have vz := (rc_add_zero w xo).mp (an_swap w xv)
  have uz := (rc_add_zero w go).mp ug
  have nv : ¬ SameRow Q v o := fun vo => free (cd_zero w hp.1 (am_trans (am_rev vz) vo))
  have ae := (am_cancel w nv (aq_comm w av (cd_axis w hv))
    (am_one_right w (cd_axis w hv))).mpr (am_trans uz (am_rev vz))
  obtain ⟨k,hk,pk⟩ := cd_move w pa am_refl ae
  exact hp.2.2.1 (factor_one w hp.1 hk pk).1

/-- The same equation holds at every prime of a power. -/
theorem op_collect_gaps (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (free : ¬ CountDvd Q e o p z)
    (pg : am_mul Q e o p g x) (xv : IntrinsicSum Q x v z) :
    ∀ q, CountPrime Q e o q → CountDvd Q e o q a →
      (¬ CountDvd Q e o q z) ∧ ∃ y, am_mul Q e o q g y ∧ IntrinsicSum Q y v z := by
  intro q hq qa
  have pq := (hs_row_cases w p q).resolve_right (fun ne =>
    (multiplicity_support w hq ((multiplicity_power w hp pow q).2 ne)).mp qa am_refl)
  exact ⟨fun qz => free (cd_move w qz (am_rev pq) am_refl),
    x,am_move w pg pq am_refl am_refl,xv⟩

#print axioms op_reduced_gap
#print axioms op_collect_gaps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
