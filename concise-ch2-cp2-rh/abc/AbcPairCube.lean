import AbcPack
import AbcSplitRadical

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m n r d t v : X}

/-- Intersecting over the larger product retains all the prime
    images needed to read two visits on any one divisor. -/
theorem abc_pair_square (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mn : CountDvd Q e o m n) (rad : AbcRadical Q e o n r)
    (two : IntrinsicSum Q e e d) (rr : am_mul Q e o r r v)
    (cap : AbcCap Q e o m d) : CountDvd Q e o m v := by
  obtain ⟨s,ms⟩ := abc_radical_exists w hm nm
  have sr : CountDvd Q e o s r := by
    refine (ms.2 r rad.1).mpr ?_
    intro p hp np cover pm
    exact (rad.2 r rad.1).mp (cd_self w rad.1) p hp np cover (cd_trans w pm mn)
  obtain ⟨h,_,ss⟩ := cd_mul w ms.1 ms.1
  exact cd_trans w ((abc_square_iff w hm nm ms two ss).mp cap) (abc_dvd_product w sr sr ss rr)

/-- Every prime image containing m also contains n. If m fails to
    divide the square of the larger radical, a cube already divides m. -/
theorem abc_pair_cube (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mn : CountDvd Q e o m n) (rad : AbcRadical Q e o n r)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (rr : am_mul Q e o r r v) (bad : ¬ CountDvd Q e o m v) :
    ∃ p j z, CountPrime Q e o p ∧ CountMultiplicity Q e o p m j ∧
      Within Q e o t j ∧ rpow_at Q e o p t z ∧ CountDvd Q e o z m := by
  have over : ¬ AbcCap Q e o m d := fun cap =>
    bad (abc_pair_square w hm nm mn rad two rr cap)
  have hd := rc_succ (count_one w) two
  obtain ⟨p,j,hp,tj,g,hg,ng,dg⟩ := abc_over_cap w hm nm hd over
  obtain ⟨u,hu,ug⟩ := (rc_cases hg).resolve_left ng
  have le : Within Q e o t j :=
    ⟨u,hu,an_swap w (az_rotate w ug (an_swap w three) (an_swap w dg))⟩
  obtain ⟨z,pz,_⟩ := abc_power w hp.1 hp.2.1 (rc_succ hd three)
  exact ⟨p,j,z,hp,tj,le,pz,(multiplicity_power_test w hp tj pz).mpr le⟩

#print axioms abc_pair_square
#print axioms abc_pair_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
