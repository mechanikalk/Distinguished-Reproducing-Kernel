import ThermalSingleRestrict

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

/-- The inverse of a compact diagonal is the cube of the reciprocal
    form, with no choice of a cube root. -/
theorem thermal_inverse_cube (w : rw_marked Q e o f M D P)
    (hq : am_mul Q e o h q e) (cube : hs_cube Q e o h d) (du : am_mul Q e o d u e) :
    hs_cube Q e o q u := by
  obtain ⟨v,qv,rv⟩ := denominator_cube w (ad_axis w (am_reverse w hq))
  obtain ⟨_,dv,_⟩ := am_total w (ad_axis w du) v
  have unit : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  have de := cube_same w (hs_cube_product w cube qv hq dv) unit
  have nd : ¬ SameRow Q d o := fun zero => am_one_live w ((am_zero w du).mpr (.inl zero))
  have vu := (am_cancel w nd dv du).mpr de
  obtain ⟨i,qq,qi⟩ := qv
  exact ⟨i,qq,am_move w qi am_refl am_refl vu⟩

/-- Any blank of any subcollection occurs at or above the
    quadrance of the nearest contact of the full collection. -/
theorem thermal_blank_minimum (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {W' V' : X → Prop} (near : NearestContact Q e o W' u p)
    (cell : RadialCell Q e o c t p) (sub : ∀ a, V' a → W' a)
    (hit : BlankOn Q e o L V' q z) : SameRow Q t q ∨ ro_less Q e o t q := by
  obtain ⟨⟨b,read⟩,a,va,lz⟩ := hit
  obtain ⟨n,zz,_⟩ := ap_total w z z
  obtain ⟨h,en⟩ := (an_group w).reversible.toProbeSum.total e n
  have other : RadialCell Q e o h q n :=
    ⟨z,b,(shell_equations (m:=o) w zz).1.mpr en,zz,read⟩
  have le := near.2.2 a z n (sub a va) (((thermal_contact_cell w ee kc lp).2 a z).1.mp lz) zz
  rcases ro_total w (ro_self w (ro_diag w near.2.1)) (ro_self w (ro_diag w zz)) with eq|lt|gt
  · exact .inl ((thermal_cell_order w cell other).2.mp eq)
  · exact .inr ((thermal_cell_order w cell other).1.mp lt)
  exact (ro_strict w (thermal_le_lt w le gt) am_refl).elim

#print axioms thermal_inverse_cube
#print axioms thermal_blank_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
