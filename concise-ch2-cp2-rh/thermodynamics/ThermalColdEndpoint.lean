import ThermalMassRadii
import ThermalPrecision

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

/-- The origin is already a two-mode measurement. At any presentation
    of its temperature the form product is one and a point interval
    occurs. Every other interval encloses that same zero. -/
theorem thermal_cold_endpoint (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (zero : ModeGeometry Q e o K L r s o e e o o o o e)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N) (cold : SameRow Q T o) :
    SameRow Q p o ∧ SameRow Q q o ∧ SameRow Q A o ∧ SameRow Q N e ∧
    EntropyBand Q e o A N o o ∧
    (∀ i j, EntropyBand Q e o A N i j → RadialLe Q e o i o ∧ RadialLe Q e o o j) ∧
    ∀ a, (∀ i j, EntropyBand Q e o A N i j → RadialLe Q e o i a ∧ RadialLe Q e o a j) ↔
      SameRow Q a o := by
  obtain ⟨po,qo⟩ := thermal_second_same w two three geo zero cold
  obtain ⟨xp,wq,pq,_,xw,_⟩ := thermal_geometry_read w geo
  have xe := am_rev ((rc_add_zero w po).mp xp)
  have we := am_rev ((rc_add_zero w qo).mp wq)
  have ao := am_trans (am_rev ((rc_add_zero w qo).mp pq)) po
  have ne := am_congr w xw am_one_left xe we
  have eo : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
  have cell : RadialCell Q e o N o o := (thermal_cell_iff w).mpr
    ⟨(ag_rows w am_refl am_refl ne).mpr eo,ro_zero,e,
      am_move w am_one_left (am_rev ne) am_refl am_refl,an_swap w eo⟩
  have az : IntrinsicSum Q A o o := (rc_add_zero w am_refl).mpr ao
  have point : EntropyBand Q e o A N o o := ⟨o,o,thermal_band_point w cell,az,az⟩
  have encl := fun i j (other : EntropyBand Q e o A N i j) =>
    And.intro (thermal_entropy_overlap w other point) (thermal_entropy_overlap w point other)
  refine ⟨po,qo,ao,ne,point,encl,?_⟩
  intro a
  constructor
  · intro all
    obtain ⟨oa,az'⟩ := all o o point
    obtain ⟨d,nd,ad⟩ := az'
    obtain ⟨b,nb,ob⟩ := oa
    exact (rc_add_zero w (thermal_gap_vanishes w ad nd ⟨b,nb,ob⟩ am_refl)).mp ad
  intro same i j band
  have pair := encl i j band
  exact ⟨thermal_le_trans w pair.1 (thermal_le_same w (am_rev same)),
    thermal_le_trans w (thermal_le_same w same) pair.2⟩

#print axioms thermal_cold_endpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
