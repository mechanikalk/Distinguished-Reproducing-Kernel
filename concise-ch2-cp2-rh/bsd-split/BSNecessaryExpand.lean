import BSRow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u t m n k y b a x : X}

/-- Separate the two squares from the two copies of the mixed product.
    Either reading determines the same output. -/
theorem bs_expand (w : rw_marked Q e o f M D P)
    (uu : am_mul Q e o u u m) (tt : am_mul Q e o t t n) (ut : am_mul Q e o u t k)
    (uy : IntrinsicSum Q u t y) (mn : IntrinsicSum Q m n b) (kk : IntrinsicSum Q k k a) :
    am_mul Q e o y y x ↔ IntrinsicSum Q b a x := by
  have grp := an_group w
  have ru := ad_axis w uu
  have rt := ad_axis w tt
  obtain ⟨_,uy',_⟩ := am_total w ru y
  obtain ⟨_,ty,_⟩ := am_total w rt y
  have left := ag_distrib w uy uu ut uy'
  have right := ag_distrib w (an_swap w uy) tt (aq_comm w ut rt) ty
  have read : ∀ {z}, am_mul Q e o y y z → IntrinsicSum Q b a z :=
    fun {_} yy => bp_grid w left right (ad_right w grp uy uy' ty yy) mn kk
  obtain ⟨_,yy,_⟩ := am_total w (an_sum_axis w ru rt uy) y
  exact ⟨fun eq => read eq,fun eq => am_move w yy am_refl am_refl (grp.single (read yy) eq)⟩

#print axioms bs_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
