import AbcBandSplit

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

/-- In c=d^j p with d<p the first prime occurs exactly j times,
    and the radical is the product of the two primes. -/
theorem abc_band_multiple (w : rw_marked Q e o f M D P)
    (hd : CountPrime Q e o d) (hp : CountPrime Q e o p)
    (dm : Within Q e o d m) (mp : Smaller Q e o m p)
    (nj : ¬ SameRow Q j o) (dy : rpow_at Q e o d j y)
    (yp : am_mul Q e o y p c) (dp : am_mul Q e o d p r) :
    CountMultiplicity Q e o d c j ∧ AbcRadical Q e o c r ∧
      CountDvd Q e o d c ∧ CountDvd Q e o p c := by
  have hy := abc_power_count w hd.1 dy
  have pd := aq_comm w dp (cd_axis w hp.1)
  have dc := cd_trans w (abc_fold_divides w hd.1 nj dy) (show CountDvd Q e o y c from ⟨p,hp.1,yp⟩)
  have pc : CountDvd Q e o p c := ⟨y,hy,aq_comm w yp (cd_axis w hp.1)⟩
  have miss : ¬ CountDvd Q e o d p := by
    intro dv
    exact read_no_back w mp (within_trans w
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (abc_prime_equal w hp hd dv)⟩ dm)
  have tj := tally_product w ((multiplicity_power w hd dy d).1 am_refl)
    (abc_lift_miss w hd hp.1 hp.2.1 miss) yp ((rc_add_zero w am_refl).mpr am_refl)
  refine ⟨tj,⟨count_mul w hd.1 hp.1 dp,?_⟩,dc,pc⟩
  intro z _
  constructor
  · intro rz q hq nq cover qc
    have prime := (count_image_prime w hq nq).mpr cover
    rcases count_euclid w prime hy hp.1 yp qc with qy|qp
    · exact cd_trans w (abc_prime_of_power w prime hd.1 dy qy)
        (cd_trans w ⟨p,hp.1,dp⟩ rz)
    exact cd_trans w qp (cd_trans w ⟨d,hd.1,pd⟩ rz)
  intro all
  exact abc_band_pair_single w hp hd dm mp
    (all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pc)
    (all d hd.1 hd.2.1 ((count_image_prime w hd.1 hd.2.1).mp hd) dc) r pd

#print axioms abc_band_multiple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
