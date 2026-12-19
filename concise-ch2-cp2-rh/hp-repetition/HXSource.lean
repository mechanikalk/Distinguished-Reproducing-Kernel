import HWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f z n u h x j v y b r s t l U H Y J : X}

/-- The two contributions from the original columns add to the
    next position of the second column. -/
theorem hx_source (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z n u h x j) (hu : am_mul Q e o z v h)
    (uv : IntrinsicSum Q u v y) (xy : IntrinsicSum Q x y b)
    (first : NormStep Q e o z n u u r s) (last : NormStep Q e o z n v v t l) :
    IntrinsicSum Q r l b := by
  obtain ⟨_,_,zu,ha,nu,dj⟩ := one
  obtain ⟨_,_,zu',ua,nu',ds⟩ := first
  obtain ⟨_,_,zv,vc,_⟩ := last
  have us := (ag_rows w am_refl (am_congr w zu' zu am_refl am_refl) am_refl).mp ua
  have vl := (ag_rows w am_refl (am_congr w zv hu am_refl am_refl) am_refl).mp vc
  have dr := (ag_rows w (am_congr w nu' nu am_refl am_refl) am_refl am_refl).mp ds
  obtain ⟨_,jy⟩ := (an_group w).reversible.toProbeSum.total j y
  have sl := raq_medial w (an_swap w ha) uv (an_swap w us) (an_swap w vl) jy
  exact defect_assoc w dr sl (az_rotate w dj jy xy)

/-- The changed column gains the old position in both readings. -/
theorem hx_shift (w : rw_marked Q e o f M D P)
    (one : HVStep Q e o z n u h U H x j Y J) (simple : NormStep Q e o z n U H r s) :
    IntrinsicSum Q r u Y ∧ IntrinsicSum Q s u J := by
  obtain ⟨_,_,Hu,a,d,zU,pa,nU,dJ⟩ := one
  obtain ⟨_,_,zU',Ha,nU',ds⟩ := simple
  have hs := (ag_rows w am_refl (am_congr w zU' zU am_refl am_refl) am_refl).mp Ha
  have dr := (ag_rows w (am_congr w nU' nU am_refl am_refl) am_refl am_refl).mp ds
  have su := an_swap w (az_rotate w (an_swap w Hu) hs pa)
  exact ⟨defect_assoc w dr su dJ,su⟩

#print axioms hx_source
#print axioms hx_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
