import OPSpacePairShift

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

variable {F J U : X}

/-- A repeated divisor in any block of width J already occurs
    at the positive index gap in the scan of step g through J. -/
theorem op_space_pair_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g) (dg : am_mul Q e o d g F)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i J → CountDvd Q e o i F)
    (yj : IntrinsicSum Q y J z) (hq : rc_count Q e o q)
    (ha : OPNearHit Q e o F y z q a) (hb : OPNearHit Q e o F y z q b)
    (ab : ¬ SameRow Q a b) :
    ∃ i x u n, OPResidueBand Q e o J i ∧ am_mul Q e o g i x ∧ am_mul Q e o x x u ∧
      IntrinsicSum Q u e n ∧ CountDvd Q e o q n := by
  rcases rc_distance w ha.1 hb.1 with ⟨i,hi,ai|bi⟩
  · obtain ⟨band,x,u,n,hit⟩ := op_space_pair_ordered w two hg dg cover yj hq ha hb ab hi ai
    exact ⟨i,x,u,n,band,hit⟩
  obtain ⟨band,x,u,n,hit⟩ :=
    op_space_pair_ordered w two hg dg cover yj hq hb ha (fun ba => ab (am_rev ba)) hi bi
  exact ⟨i,x,u,n,band,hit⟩

/-- One fixed product captures all shared divisors, independently
    of the location of the block in the original scan. -/
theorem op_space_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g) (dg : am_mul Q e o d g F)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i J → CountDvd Q e o i F)
    (yj : IntrinsicSum Q y J z) (hq : rc_count Q e o q)
    (ha : OPNearHit Q e o F y z q a) (hb : OPNearHit Q e o F y z q b)
    (ab : ¬ SameRow Q a b) (batch : OPBatch Q e o g o J U) : CountDvd Q e o q U := by
  obtain ⟨i,x,u,n,band,gi,xx,ue,qn⟩ := op_space_pair_gap w two hg dg cover yj hq ha hb ab
  exact cd_trans w qn (op_batch_include w hg (rc_null am_refl) batch band gi
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1 xx ue)

#print axioms op_space_pair_gap
#print axioms op_space_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
