import ThermalBalance
import ThermalRadialCell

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

/-- Normalize both masses by the measured total. Their sum is the
    recovered unit, and the two fractions are unique on rows. -/
theorem thermal_pool_fractions (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b) (ab : IntrinsicSum Q a b t) :
    ∃ u v, ro_positive Q e o u ∧ ro_positive Q e o v ∧ IntrinsicSum Q u v e ∧
      am_mul Q e o t u a ∧ am_mul Q e o t v b ∧
      (∀ i, am_mul Q e o t i a ↔ SameRow Q i u) ∧
      (∀ j, am_mul Q e o t j b ↔ SameRow Q j v) := by
  have pt := ro_rise w pa.1 pb ab
  obtain ⟨u,pu,tu,us⟩ := thermal_divide w pt pa
  obtain ⟨v,pv,tv,vs⟩ := thermal_divide w pt pb
  obtain ⟨h,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  obtain ⟨s,th,_⟩ := am_total w (ad_axis w tu) h
  have st := (an_group w).single (ag_distrib w uv tu tv th) ab
  have he := (am_cancel w pt.2 th (am_one_right w (ad_axis w tu))).mpr st
  exact ⟨u,v,pu,pv,(ag_rows w am_refl am_refl he).mp uv,tu,tv,us,vs⟩

/-- The ratio of two ordered masses is a measured diagonal. -/
theorem thermal_pool_ratio (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b) (lt : ro_less Q e o a b) :
    ∃ x q r, am_mul Q e o a x b ∧ ro_less Q e o e x ∧ RadialCell Q e o x q r := by
  obtain ⟨x,_,ax,_⟩ := thermal_divide w pa pb
  have ex := (ro_dilate w pa (am_one_right w (ad_axis w ax)) ax).mpr lt
  refine ⟨x,?_⟩
  obtain ⟨r,pr,er⟩ := ex
  obtain ⟨q,s,cell⟩ := thermal_cell_exists w ((shell_compact_range w).mpr ⟨r,er,pr.1⟩)
  exact ⟨q,s,ax,⟨r,pr,er⟩,cell⟩

/-- At equal totals the first lower endpoint equals the second upper
    endpoint. Both products give exactly the mass that changed sides. -/
theorem thermal_pool_tie (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b t) (AB : IntrinsicSum Q A B t)
    (ax : am_mul Q e o A x a) (by' : am_mul Q e o b y B)
    (cx : RadialCell Q e o x q r) (cy : RadialCell Q e o y s v) :
    ∃ z, IntrinsicSum Q A z a ∧ IntrinsicSum Q b z B ∧
      am_mul Q e o a q z ∧ am_mul Q e o b v z := by
  obtain ⟨_,_,_,er,xq,_⟩ := thermal_cell_read w cx
  obtain ⟨_,_,_,ev,_⟩ := thermal_cell_read w cy
  obtain ⟨z,Ar,_⟩ := am_total w (ad_axis w ax) r
  have Az := ag_distrib w er (am_one_right w (ad_axis w ax)) Ar ax
  have bz := az_difference w ab AB Az
  obtain ⟨i,bv,_⟩ := am_total w (ad_axis w by') v
  have bi := ag_distrib w ev (am_one_right w (ad_axis w by')) bv by'
  exact ⟨z,Az,bz,am_compose w ax xq Ar,am_move w bv am_refl am_refl
    ((an_group w).cancel bi bz am_refl)⟩

#print axioms thermal_pool_fractions
#print axioms thermal_pool_ratio
#print axioms thermal_pool_tie
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
