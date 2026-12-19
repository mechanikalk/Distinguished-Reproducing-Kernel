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
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {U H V G Y J K Z U₁ H₁ V₁ G₁ U₂ H₂ V₂ G₂ A B R S T N : X}

/-- A common scalar multiplying two successive positions also multiplies
    the next one. The lower summand cancels even when a position vanishes. -/
theorem hx_scale (w : rw_marked Q e o f M D P)
    (nv : am_mul Q e o n v p) (ty : am_mul Q e o t y q) (bp : IntrinsicSum Q b p q)
    (av : am_mul Q e o a v r) (ay : am_mul Q e o a y s)
    (nr : am_mul Q e o n r u) (ts : am_mul Q e o t s h) (du : IntrinsicSum Q d u h) :
    am_mul Q e o a b d := by
  obtain ⟨_,ab,_⟩ := am_total w (ad_axis w av) b
  have split := ag_distrib w bp ab (packet_commute w nv av nr) (packet_commute w ty ay ts)
  exact am_move w ab am_refl am_refl
    ((an_group w).cancel (an_swap w split) (an_swap w du) am_refl)

/-- Two sums in the original update give the sum in the next update. -/
theorem hx_add (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v g y k)
    (both : NormStep Q e o z n U H Y J)
    (uv : IntrinsicSum Q u v U) (hg : IntrinsicSum Q h g H) :
    IntrinsicSum Q x y Y ∧ IntrinsicSum Q j k J := by
  obtain ⟨_,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨_,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  have pair := combine_step w one two
    ⟨_,_,am_one_left,am_one_left,uv⟩ ⟨_,_,am_one_left,am_one_left,hg⟩
    ⟨_,_,am_one_left,am_one_left,xy⟩ ⟨_,_,am_one_left,am_one_left,jk⟩
  have same := hj_step_unique w pair both am_refl am_refl
  exact ⟨(ag_rows w am_refl am_refl same.1).mp xy,(ag_rows w am_refl am_refl same.2).mp jk⟩

/-- Adding the position to a reading multiplied by a count advances the count. -/
theorem hx_increment (w : rw_marked Q e o f M D P)
    (inc : IntrinsicSum Q a e c) (ay : am_mul Q e o a y s) (sy : IntrinsicSum Q s y t) :
    am_mul Q e o c y t := by
  obtain ⟨_,cy,_⟩ := am_total w (an_sum_axis w (ad_axis w ay) am_unit inc) y
  exact am_move w cy am_refl am_refl ((an_group w).single (ad_right w (an_group w) inc ay am_one_left cy) sy)

/-- Apply the same elimination to the second position and to the two
    diagonals of the changed columns. No diagonal is assumed zero. -/
theorem hx_next (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z n v g y k) (two : NormStep Q e o z n y k b l)
    (left : NormStep Q e o z n U H U₁ H₁) (right : NormStep Q e o z n V G V₁ G₁)
    (next : NormStep Q e o z n U₁ H₁ U₂ H₂) (last : NormStep Q e o z n V₁ G₁ V₂ G₂)
    (first : IntrinsicSum Q U G r) (mid : IntrinsicSum Q U₁ G₁ s)
    (final : IntrinsicSum Q U₂ G₂ d) (av : am_mul Q e o a v r) (ay : am_mul Q e o a y s) :
    am_mul Q e o a b d := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,en⟩ := add e n
  obtain ⟨t,qt⟩ := add q z
  obtain ⟨_,nz⟩ := add n z
  have saved := one
  obtain ⟨_,_,zv,_,nv,_⟩ := saved
  have rn := ad_axis w nv
  have rt := an_sum_axis w (an_sum_axis w am_unit rn en) (ad_axis w zv) qt
  obtain ⟨_,ty,_⟩ := am_total w rt y
  obtain ⟨_,nr,_⟩ := am_total w rn r
  obtain ⟨_,ts,_⟩ := am_total w rt s
  exact hx_scale w nv ty
    (continuant w nz (an_swap w (az_rotate w en nz qt)) one two nv ty) av ay nr ts
    (hj_diagonals w en qt left right next last first mid final nr ts)

#print axioms hx_scale
#print axioms hx_add
#print axioms hx_increment
#print axioms hx_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
