import ThermalModeRadius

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

/-- The first quadrance is twice the positive ratio. Its
    nonnegative remainder to the first squared radius gives T < p. -/
theorem thermal_cold_temperature (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (pt : ro_positive Q e o T) : ro_less Q e o T p := by
  obtain ⟨_,_,a,_,tt,_,_,_,cell⟩ := thermal_outer_mode w two three geo pt
  obtain ⟨_,_,_,_,_,g,_,ag,ng⟩ := thermal_cell_read w cell
  exact thermal_strict_weak (b:=a) w ⟨T,pt,tt⟩ ⟨g,ng,ag⟩

/-- The ordering of the two measured squared radii gives
    p + q < p + p. Doubling compares the upper entropy endpoint
    with four copies of the same squared radius that controls T. -/
theorem thermal_cold_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (pt : ro_positive Q e o T) (aa : IntrinsicSum Q A A u) :
    ∃ v, am_mul Q e o c p v ∧ ro_less Q e o u v ∧ ro_less Q e o T p := by
  have qp := (thermal_outer_mode w two three geo pt).2.1
  have pq := (thermal_geometry_read w geo).2.2.1
  obtain ⟨z,pp⟩ := (an_group w).reversible.toProbeSum.total p p
  obtain ⟨v,zz⟩ := (an_group w).reversible.toProbeSum.total z z
  have az := (thermal_translate w pq pp).mp qp
  exact ⟨v,am_compose w four (thermal_twice w two pp) (thermal_twice w two zz),
    thermal_add_lt w az az aa zz,thermal_cold_temperature w two three geo pt⟩

#print axioms thermal_cold_temperature
#print axioms thermal_cold_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
