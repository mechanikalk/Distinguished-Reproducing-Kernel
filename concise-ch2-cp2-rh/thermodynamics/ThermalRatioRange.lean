import ThermalScalarModes
import ThermalBlankShell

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

/-- Doubling a positive ratio must give a quadrance with positive
    spread. Conversely this one measurement suffices to construct
    both modes at the proposed ratio, including non-count ratios. -/
theorem thermal_ratio_range (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (pt : ro_positive Q e o T) :
    (∃ x W p q A G N, ModeGeometry Q e o K L r s T x W p q A G N) ↔
      ∃ t, IntrinsicSum Q T T t ∧ ro_less Q e o t e := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,geo⟩
    obtain ⟨_,_,t,u,tt,tu,_,pu,_⟩ := thermal_outer_mode w two three geo pt
    exact ⟨t,tt,u,pu,tu⟩
  rintro ⟨t,tt,u,pu,tu⟩
  have pos := ro_rise w pt.1 pt tt
  obtain ⟨_,i,cell⟩ := thermal_blank_shell w pos.1 pu tu
  obtain ⟨ph,_,_,_,ht,_⟩ := thermal_cell_read w cell
  obtain ⟨S,y,z,j,B,H,R,ps,geo⟩ := thermal_scalar_modes w kc lp two three (ro_times w ph pos ht)
  obtain ⟨_,_,_,_,ss,_,_,_,first⟩ := thermal_outer_mode w two three geo ps
  have same := (thermal_cell_order w first cell).2.mp am_refl
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have st := (am_cancel w pr.2 ((ri_double w two).mpr ss) ((ri_double w two).mpr tt)).mpr same
  obtain ⟨a,b,g,t',u',Y,Z,d,c,k,D',C,J,rs,rest⟩ := geo
  exact ⟨y,z,i,j,B,H,R,a,b,g,t',u',Y,Z,d,c,k,D',C,J,am_move w rs am_refl st am_refl,rest⟩

/-- Every positive ratio admitting the two modes has other measured
    ratios on both sides within any proposed strict comparison. The
    construction bisects actual scalar differences in the solution. -/
theorem thermal_ratio_interior (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N) (pt : ro_positive Q e o T) :
    (∀ a, ro_real_square Q e o a → ro_less Q e o a T →
      ∃ S y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R ∧
        ro_positive Q e o S ∧ ro_less Q e o a S ∧ ro_less Q e o S T) ∧
    (∀ a, ro_less Q e o T a →
      ∃ S y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R ∧
        ro_positive Q e o S ∧ ro_less Q e o T S ∧ ro_less Q e o S a) := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨c,pc,rc,_⟩ := thermal_divide w pr (ro_unit w)
  obtain ⟨t,tt,te⟩ := (thermal_ratio_range w kc lp two three pt).mp ⟨x,W,p,q,A,G,N,geo⟩
  have tc := (ro_dilate w pr ((ri_double w two).mpr tt) rc).mpr te
  have middle : ∀ a b, ro_real_square Q e o a → ro_less Q e o a b →
      ∃ S, ro_positive Q e o S ∧ ro_less Q e o a S ∧ ro_less Q e o S b := by
    rintro a b na ⟨d,pd,ad⟩
    obtain ⟨v,pv,rv,_⟩ := thermal_divide w pr pd
    obtain ⟨S,av⟩ := (an_group w).reversible.toProbeSum.total a v
    exact ⟨S,ro_rise w na pv av,⟨v,pv,av⟩,v,pv,thermal_regroup w av ((ri_double w two).mp rv) ad⟩
  have modes : ∀ S, ro_positive Q e o S → ro_less Q e o S c →
      ∃ y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R := by
    intro S ps sc
    obtain ⟨a,ss⟩ := (an_group w).reversible.toProbeSum.total S S
    exact (thermal_ratio_range w kc lp two three ps).mpr
      ⟨a,ss,(ro_dilate w pr ((ri_double w two).mpr ss) rc).mp sc⟩
  constructor
  · intro a na at'
    obtain ⟨S,ps,as',st⟩ := middle _ _ na at'
    obtain ⟨y,z,i,j,B,H,R,pair⟩ := modes S ps (ro_trans w st tc)
    exact ⟨S,y,z,i,j,B,H,R,pair,ps,as',st⟩
  intro a ta
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pt) ta)
  have pair : ∃ S, ro_positive Q e o S ∧ ro_less Q e o T S ∧
      ro_less Q e o S a ∧ ro_less Q e o S c := by
    obtain ⟨S,ps,ts,sc⟩ := middle _ _ pt.1 tc
    rcases ro_total w (ro_self w pa.1) (ro_self w pc.1) with ac|ac|ca
    · exact ⟨S,ps,ts,ro_lt_rows w sc am_refl (am_rev ac),sc⟩
    · obtain ⟨U,pu,tu,ua⟩ := middle _ _ pt.1 ta
      exact ⟨U,pu,tu,ua,ro_trans w ua ac⟩
    exact ⟨S,ps,ts,ro_trans w sc ca,sc⟩
  obtain ⟨S,ps,ts,sa,sc⟩ := pair
  obtain ⟨y,z,i,j,B,H,R,read⟩ := modes S ps sc
  exact ⟨S,y,z,i,j,B,H,R,read,ps,ts,sa⟩

#print axioms thermal_ratio_range
#print axioms thermal_ratio_interior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
