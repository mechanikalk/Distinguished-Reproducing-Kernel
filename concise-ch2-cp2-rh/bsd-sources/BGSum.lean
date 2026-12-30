import BPContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d k l n q r t u v x y R W : X}

/-- The anchor cancels the two unit shifts in the sum of the abscissas. -/
theorem bg_sum (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (Wn : IntrinsicSum Q W n o)
    (ea : IntrinsicSum Q e a x) (eb : IntrinsicSum Q e b y)
    (wx : IntrinsicSum Q W x l) (ly : IntrinsicSum Q l y R) : IntrinsicSum Q a b R := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,xy⟩ := total x y
  obtain ⟨_,ab⟩ := total a b
  have sum := defect_assoc w Wn (bp_grid w ea eb xy two ab) (az_rotate w wx xy ly)
  exact (ag_rows w am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w sum))).mp ab

/-- Equal displacement sums and equal products of the translated distances
    determine the two displacements up to interchange. -/
theorem bg_pairs (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b R) (cd : IntrinsicSum Q c d R)
    (qa : IntrinsicSum Q q a r) (qb : IntrinsicSum Q q b t)
    (qc : IntrinsicSum Q q c u) (qd : IntrinsicSum Q q d v)
    (rt : am_mul Q e o r t k) (uv : am_mul Q e o u v k) :
    SameRow Q c a ∨ SameRow Q c b := by
  have grp := an_group w
  obtain ⟨_,ac⟩ := grp.reversible.onto a c
  have db := az_difference w cd ab ac
  rcases bp_pair w rt uv (bp_sum w qa qc ac) (bp_sum w qd qb db) with ru|tu
  · exact .inl (grp.cancel qc qa (am_rev ru))
  exact .inr (grp.cancel qc qb (am_rev tu))

#print axioms bg_sum
#print axioms bg_pairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
