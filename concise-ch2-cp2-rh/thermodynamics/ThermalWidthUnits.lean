import ThermalFactors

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

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Repeat the quadrance addition rule, recording the width in
    units of one increment. At step i the transported width is u^i.
    This recursion makes sense even when the actual increment is zero. -/
def WidthUnits (Q : X → X → Prop) (e o u n G : X) : Prop :=
  ∀ F : X → X → Prop,
    (∀ j v, SameRow Q j o → SameRow Q v o → F j v) →
    (∀ j k v z r, F j v → IntrinsicSum Q j e k → rpow_at Q e o u j r →
      IntrinsicSum Q v r z → F k z) → F n G

theorem thermal_width_units (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (cn : rc_count Q e o n) :
    ∃ G, WidthUnits Q e o u n G := by
  refine rc_induct cn (fun j => ∃ G, WidthUnits Q e o u j G) ?_ ?_
  · exact fun j jo => ⟨o,fun _ base _ => base j o jo am_refl⟩
  rintro j k cj ⟨v,prev⟩ jk
  obtain ⟨r,_,uj,_⟩ := rpow_total w ru cj
  obtain ⟨z,vr⟩ := (an_group w).reversible.toProbeSum.total v r
  exact ⟨z,fun F base step => step j k v z r (prev F base step) jk uj vr⟩

/-- With a measured increment d = 1-u, the transported widths add
    up exactly to 1-u^n. -/
theorem thermal_width_factor (w : rw_marked Q e o f M D P)
    (ud : IntrinsicSum Q u d e) (un : rpow_at Q e o u n r)
    (units : WidthUnits Q e o u n G) (dg : am_mul Q e o d G q) :
    IntrinsicSum Q r q e := by
  refine units (fun i v => ∀ t a, rpow_at Q e o u i t → am_mul Q e o d v a →
    IntrinsicSum Q t a e) ?_ ?_ r q un dg
  · intro i v io vo t a ui dv
    exact (rc_add_zero w ((am_zero w dv).mpr (.inr vo))).mpr ((rpow_zero_iff w ui.1 io).mp ui)
  intro j k v z s ih jk uj vs t a uk dz
  obtain ⟨b,dv,_⟩ := am_total w (ad_axis w dz) v
  obtain ⟨c,ds,_⟩ := am_total w (ad_axis w dz) s
  have us := (rpow_step w uj jk).mp uk
  have tc := ad_right w (an_group w) ud us ds am_one_left
  exact az_rotate w tc (an_swap w (ag_distrib w vs dv ds dz)) (ih s b uj dv)

/-- At coincident units the same recursion reads back the count.
    No cancellation with a zero width is used. -/
theorem thermal_width_at_unit (w : rw_marked Q e o f M D P)
    (ue : SameRow Q u e) (units : WidthUnits Q e o u n G) : SameRow Q G n := by
  refine units (fun j v => SameRow Q v j) ?_ ?_
  · exact fun _ _ jo vo => am_trans vo (am_rev jo)
  intro j k v z r vj jk uj vr
  have re := rpow_congr w uj (rpow_unit w (rpow_count uj)) ue am_refl
  exact (an_group w).single ((ag_rows w vj re am_refl).mp vr) jk

/-- The reading is unique on all rows, including the unit. -/
theorem thermal_width_single (w : rw_marked Q e o f M D P)
    (un : rpow_at Q e o u n r)
    (one : WidthUnits Q e o u n G) (two : WidthUnits Q e o u n H) :
    SameRow Q G H := by
  obtain ⟨d,ud⟩ := (an_group w).reversible.onto u e
  rcases ro_cases w d with zero|live
  · have ue := (rc_add_zero w zero).mp ud
    exact am_trans (thermal_width_at_unit w ue one) (am_rev (thermal_width_at_unit w ue two))
  have rd := az_diff_axis w un.1 am_unit ud
  obtain ⟨a,da,_⟩ := am_total w rd G
  obtain ⟨b,db,_⟩ := am_total w rd H
  exact (am_cancel w live da db).mpr ((an_group w).cancel
    (thermal_width_factor w ud un one da) (thermal_width_factor w ud un two db) am_refl)

#print axioms WidthUnits
#print axioms thermal_width_units
#print axioms thermal_width_factor
#print axioms thermal_width_at_unit
#print axioms thermal_width_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
