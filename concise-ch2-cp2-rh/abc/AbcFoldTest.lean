import AbcFoldRecord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u g v L n d H E q x y z p : X}

/-- Equal endpoint readings put p in the gap y = gdE. Since d
    divides g and p misses the old product ugv, only E can supply p. -/
theorem abc_fold_test (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hg : rc_count Q e o g) (hv : rc_count Q e o v)
    (prod : am_mul Q e o u g L) (last : am_mul Q e o L v n)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dH : Within Q e o d H)
    (all : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e ∧ CountDvd Q e o i g)
    (hE : rc_count Q e o E) (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (xy : IntrinsicSum Q x y z) (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p n)
    (diff : CongruentCount Q e o p x z) : CountDvd Q e o p E := by
  have pg : ¬ CountDvd Q e o p g := fun hit =>
    miss ((abc_support_product w hu hg hv prod last hp).mpr (.inr (.inl hit)))
  have dg := (all d hd nd dH).2.2
  have hq := count_mul w hd hE dE
  have py := residue_gap_dvd w hp.1 (count_mul w hg hq gq) xy diff
  have pq := (count_euclid w hp hg hq gq py).resolve_left pg
  exact (count_euclid w hp hd hE dE pq).resolve_left fun pd => pg (cd_trans w pd dg)

#print axioms abc_fold_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
