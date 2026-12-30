import RHJoinedReturn
import RHBandGrid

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

/-- A rectangular grid for the two independent count labels p and q.
    Its coordinates satisfy r+u=p, s+v=q. The symmetric degree is
    k=r+v and the determinant exponent is a=s-(u+v). -/
def BranchCell (Q : X → X → Prop) (e o p q r s u v a k : X) :=
  rc_count Q e o r ∧ rc_count Q e o s ∧ rc_count Q e o u ∧ rc_count Q e o v ∧
    IntrinsicSum Q r u p ∧ IntrinsicSum Q s v q ∧ IntrinsicSum Q r v k ∧
    ∃ d, IntrinsicSum Q u v d ∧ IntrinsicSum Q d a s

theorem sphere_total (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (ru : IntrinsicSum Q r u p) (sv : IntrinsicSum Q s v q) :
    ∃ a k, BranchCell Q e o p q r s u v a k ∧ Whole Q e o a ∧ rc_count Q e o k := by
  have add := (an_group w).reversible
  obtain ⟨d,uv⟩ := add.toProbeSum.total u v
  obtain ⟨a,da⟩ := add.onto d s
  obtain ⟨k,rv⟩ := add.toProbeSum.total r v
  exact ⟨a,k,⟨hr,hs,hu,hv,ru,sv,rv,d,uv,da⟩,
    band_whole w hs (count_add w hu hv uv) da,count_add w hr hv rv⟩

/-- At p=q the determinant equation becomes a+2v=r, exactly
    the existing square grid. No equality of point names is used. -/
theorem sphere_diagonal (w : rw_marked Q e o f M D P) :
    BranchCell Q e o l l r s u v a k ↔ BandCell Q e o l r s u v ∧ BandLabel Q r v a k := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨b,va⟩ := add v a
  constructor
  · rintro ⟨hr,hs,hu,hv,ru,sv,rv,d,uv,da⟩
    obtain ⟨t,vv⟩ := add v v
    obtain ⟨i,ta⟩ := add t a
    have ub := az_rotate w uv va da
    have vb := az_rotate w vv va ta
    have ui := az_rotate w ub (an_swap w vb) sv
    exact ⟨⟨hr,hs,hu,hv,ru,sv⟩,t,vv,
      (ag_rows w am_refl am_refl (g.cancel ui (an_swap w ru) am_refl)).mp ta,rv⟩
  rintro ⟨⟨hr,hs,hu,hv,ru,sv⟩,t,vv,ta,rv⟩
  obtain ⟨d,uv⟩ := add u v
  obtain ⟨j,ub⟩ := add u b
  have vb := az_rotate w vv va ta
  have jv := defect_assoc w ub (an_swap w vb) (an_swap w ru)
  have js := g.cancel (an_swap w jv) (an_swap w sv) am_refl
  exact ⟨hr,hs,hu,hv,ru,sv,rv,d,uv,(ag_rows w am_refl am_refl js).mp
    (defect_assoc w uv va ub)⟩

#print axioms BranchCell
#print axioms sphere_total
#print axioms sphere_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
