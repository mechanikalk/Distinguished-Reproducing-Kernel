import RHSphereBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Every trivial label lies at r=v=0, s=q, u=p with p=q. -/
theorem sphere_corner (w : rw_marked Q e o f M D P)
    (cell : BranchCell Q e o p q r s u v a k)
    (ao : SameRow Q a o) (ko : SameRow Q k o) :
    SameRow Q p q ∧ SameRow Q r o ∧ SameRow Q s q ∧ SameRow Q u p ∧ SameRow Q v o := by
  obtain ⟨hr,_,_,hv,ru,sv,rv,d,uv,da⟩ := cell
  obtain ⟨ro,vo⟩ := ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hv)
    ((ag_rows w am_refl am_refl ko).mp rv)
  have up := (rc_add_zero w ro).mp (an_swap w ru)
  have sq := (rc_add_zero w vo).mp sv
  have us := am_trans ((rc_add_zero w vo).mp uv) ((rc_add_zero w ao).mp da)
  exact ⟨am_trans (am_rev up) (am_trans us sq),ro,sq,up,vo⟩

/-- A trivial cell exists exactly on the diagonal, with no choice of
    representatives or independent fixed-vector premise. -/
theorem sphere_fixed (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p) :
    (∃ r s u v, BranchCell Q e o p q r s u v o o) ↔ SameRow Q p q := by
  constructor
  · rintro ⟨_,_,_,_,cell⟩
    exact (sphere_corner w cell am_refl am_refl).1
  intro pq
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨o,q,p,o,rc_null am_refl,count_move w hp pq,hp,rc_null am_refl,
    (zero p).1,(zero q).2,(zero o).2,p,(zero p).2,(rc_add_zero w am_refl).mpr pq⟩

#print axioms sphere_corner
#print axioms sphere_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
