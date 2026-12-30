import ThermalOrthogonalRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- Keep the intermediate perpendicular reading on changing
    from the matched sphere to the sphere of the unit. -/
def ProjectionSpan (Q : X → X → Prop) (e o q x y : X) : Prop :=
  ∃ b, OrthogonalRead Q e o q x b ∧ OrthogonalRead Q e o e b y

/-- The width is a consequence of reading both spheres. -/
theorem thermal_span_iff (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t) :
    ProjectionSpan Q e o q x y ↔
      ro_real_square Q e o x ∧ RadialLe Q e o x q ∧ IntrinsicSum Q x t y := by
  constructor
  · rintro ⟨b,left,right⟩
    obtain ⟨nx,nb,xb⟩ := (thermal_orthogonal_iff w).mp left
    obtain ⟨_,_,by'⟩ := (thermal_orthogonal_iff w).mp right
    exact ⟨nx,⟨b,nb,xb⟩,an_swap w (az_difference w qt by' (an_swap w xb))⟩
  rintro ⟨nx,⟨b,nb,xb⟩,xt⟩
  exact ⟨b,(thermal_orthogonal_iff w).mpr ⟨nx,nb,xb⟩,
    (thermal_orthogonal_iff w).mpr ⟨nb,ro_add w nx pt.1 xt,az_rotate w (an_swap w xb) xt qt⟩⟩

theorem thermal_span_order (w : rw_marked Q e o f M D P)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (span : ProjectionSpan Q e o q x y) :
    ro_less Q e o x y ∧ ro_less Q e o x e ∧ RadialLe Q e o y e := by
  obtain ⟨_,le,xt⟩ := (thermal_span_iff w qt pt).mp span
  obtain ⟨_,_,last⟩ := span
  obtain ⟨b,_,be⟩ := (thermal_orthogonal_iff w).mp last
  exact ⟨⟨t,pt,xt⟩,thermal_le_lt w le ⟨t,pt,qt⟩,⟨_,b,an_swap w be⟩⟩

/-- The pulled-back range is the entire compact projection.
    Neither side of this test uses a counting condition. -/
theorem thermal_span_scale (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o t) (ph : ro_positive Q e o h)
    (ht : am_mul Q e o h t e) (tm : am_mul Q e o t m q) (ta : am_mul Q e o t a x) :
    ShellProjection Q e o m a ↔ ro_real_square Q e o x ∧ RadialLe Q e o x q := by
  constructor
  · intro obs
    obtain ⟨na,le⟩ := (thermal_projection_iff w).mp obs
    exact ⟨ro_product w pt.1 na ta,thermal_le_scale w pt.1 le ta tm⟩
  rintro ⟨nx,le⟩
  obtain ⟨_,hx,_⟩ := am_total w (ad_axis w ht) x
  obtain ⟨_,hq,_⟩ := am_total w (ad_axis w ht) q
  have ha := am_move w hx am_refl am_refl (am_rev (am_assoc w ht ta am_one_left hx))
  have hm := am_move w hq am_refl am_refl (am_rev (am_assoc w ht tm am_one_left hq))
  exact (thermal_projection_iff w).mpr ⟨ro_product w ph.1 nx ha,thermal_le_scale w ph.1 le ha hm⟩

#print axioms ProjectionSpan
#print axioms thermal_span_iff
#print axioms thermal_span_order
#print axioms thermal_span_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
