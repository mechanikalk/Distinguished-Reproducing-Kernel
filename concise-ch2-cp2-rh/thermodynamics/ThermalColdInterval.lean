import ThermalCoupledBand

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
variable {e o f r s T x W p q A G N : X}

/-- The two measured cells give a band from the sum of the squared
    radii and quadrances to twice the sum of the squared radii. The
    outer squared radius is strictly below its lower endpoint. Overlap transfers
    the comparison to every other band of this same observation. -/
theorem thermal_cold_interval (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N) (pt : ro_positive Q e o T) :
    ∃ l u, EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧
      ro_less Q e o p l ∧ RadialLe Q e o l u ∧
      ∀ i j, EntropyBand Q e o A N i j → RadialLe Q e o i u ∧ ro_less Q e o p j := by
  obtain ⟨pq,_,t,_,tt,_⟩ := thermal_outer_mode w two three geo pt
  obtain ⟨b,_,h,rt,sb,tb,band⟩ := thermal_mode_band w two tt geo
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have positive := ro_rise w pt.1 pt tt
  have pg := ro_times w pr positive rt
  have pb := (ro_pos_iff w).mpr ((ro_dilate w ps (am_zero_right w (ad_axis w sb)) sb).mpr
    ((ro_pos_iff w).mp pg))
  have ph := ro_rise w positive.1 pb tb
  obtain ⟨l,ah⟩ := (an_group w).reversible.toProbeSum.total A h
  obtain ⟨u,aa⟩ := (an_group w).reversible.toProbeSum.total A A
  have direct : EntropyBand Q e o A N l u := ⟨h,A,band,ah,aa⟩
  have pa : ro_less Q e o p A := ⟨q,pq,(thermal_geometry_read w geo).2.2.1⟩
  have pl := ro_trans w pa (show ro_less Q e o A l from ⟨h,ph,ah⟩)
  exact ⟨l,u,direct,aa,pl,thermal_entropy_overlap w direct direct,fun _ _ other =>
    ⟨thermal_entropy_overlap w other direct,
      thermal_strict_weak w pl (thermal_entropy_overlap w direct other)⟩⟩

#print axioms thermal_cold_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
