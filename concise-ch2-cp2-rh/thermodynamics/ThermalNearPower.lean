import ThermalDoubleRaw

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

/-- For every positive count i a scalar strictly below the unit
    has its i-th power above the given p. The gap is divided into
    i+1 parts inside the recovered arithmetic. -/
theorem thermal_near_power (w : rw_marked Q e o f M D P)
    (ci : rc_count Q e o i) (pi' : ro_positive Q e o i)
    (pp : ro_positive Q e o p) (pe : ro_less Q e o p e) :
    ∃ u v, ro_positive Q e o u ∧ ro_less Q e o u e ∧
      rpow_at Q e o u i v ∧ ro_less Q e o p v := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,pb,pm⟩ := pe
  obtain ⟨j,ie⟩ := add i e
  obtain ⟨d,pd,jd,_⟩ := thermal_divide w (ro_rise w pi'.1 (ro_unit w) ie) pb
  have ri := am_star_axis w (ro_self w pi'.1)
  obtain ⟨z,iz,_⟩ := am_total w ri d
  have zd := ad_right w (an_group w) ie iz am_one_left jd
  obtain ⟨u,pz⟩ := add p z
  obtain ⟨r,pr⟩ := add p d
  have ud := thermal_regroup w pz zd pm
  have rz := thermal_regroup w pr (an_swap w zd) pm
  have pu := ro_rise w pp.1 (ro_times w pi' pd iz) pz
  have ue : ro_less Q e o u e := ⟨d,pd,ud⟩
  obtain ⟨h,dh⟩ := (an_group w).reversible.onto d o
  obtain ⟨s,ih,_⟩ := am_total w ri h
  have es := ro_back w rz (ag_distrib w dh iz ih (am_zero_right w ri))
  obtain ⟨a,_,ma⟩ := thermal_count_mean w (am_star_axis w (ro_self w pu.1)) ci pi'
  have ha := thermal_mean_floor w pu (ro_strict w ue) (ro_back w ud dh) pi' ma
  obtain ⟨v,l,uv,ia,el⟩ := ma
  have rv := thermal_le_add w (thermal_le_same w am_refl)
    (thermal_le_scale w pi'.1 ha ih ia) es el
  exact ⟨u,v,pu,ue,uv,thermal_strict_weak w ⟨d,pd,pr⟩ rv⟩

/-- Realize the reciprocal as a form diagonal away from the origin. -/
theorem thermal_near_point (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (ue : ro_less Q e o u e) :
    ∃ x h, hs_pair Q e o true e x e x h ∧ am_mul Q e o u h e ∧ ¬ SameRow Q x o := by
  have ru := am_star_axis w (ro_self w pu.1)
  obtain ⟨h,_,uh,_⟩ := thermal_divide w pu (ro_unit w)
  have eh := (ro_dilate w pu (am_one_right w ru) uh).mpr ue
  obtain ⟨t,pt,et⟩ := eh
  obtain ⟨x,hx⟩ := (shell_compact_range w).mpr ⟨t,et,pt.1⟩
  obtain ⟨v,xv,_⟩ := ap_total w x x
  have vt := (an_group w).cancel ((shell_equations (m:=o) w xv).1.mp hx) et am_refl
  exact ⟨x,h,hx,uh,fun xo => pt.2 (am_trans (am_rev vt) ((ah_anisotropic w xv).mpr xo))⟩

#print axioms thermal_near_power
#print axioms thermal_near_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
