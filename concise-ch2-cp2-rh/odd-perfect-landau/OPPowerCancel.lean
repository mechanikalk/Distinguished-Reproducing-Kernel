import OPStrip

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

/-- A factor missed by the prime contributes zero to its multiplicity.
    The prime power therefore passes the same test on the other factor. -/
theorem op_power_cancel (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ CountDvd Q e o p a) (ab : am_mul Q e o a b s) (ds : CountDvd Q e o d s) :
    CountDvd Q e o d b := by
  rcases hs_row_cases w b o with bo|nb
  · have hd := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
    exact cd_zero w hd bo
  have live : ¬ SameRow Q a o := fun ao => na (cd_zero w hp.1 ao)
  obtain ⟨j,ta⟩ := tally_exists w (hit_weight w p) ha live
  obtain ⟨m,tb⟩ := tally_exists w (hit_weight w p) hb nb
  have jo := (hs_row_cases w j o).resolve_right
    (fun nj => na ((multiplicity_support w hp ta).mpr nj))
  have jm : IntrinsicSum Q j m m := an_swap w ((rc_add_zero w jo).mpr am_refl)
  have ts := tally_product w ta tb ab jm
  exact (multiplicity_power_test w hp tb pow).mpr ((multiplicity_power_test w hp ts pow).mp ds)

#print axioms op_power_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
