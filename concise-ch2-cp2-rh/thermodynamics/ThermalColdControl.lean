import ThermalColdScale
import ThermalColdInterval
import ThermalScalarModes
import ThermalModeMaximum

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

/-- For each positive scalar tolerance the measured geometry realizes
    a positive threshold. Every positive mode at or below it has a
    direct entropy interval inside that tolerance, and no alternative
    interval for the same modes separates from it. -/
theorem thermal_cold_control (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (four : am_mul Q e o r r c) :
    ∀ d, ro_positive Q e o d →
      ∃ T x W p q A G N, ro_positive Q e o T ∧ ro_less Q e o T d ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧ am_mul Q e o c p d ∧
        ∀ S y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R →
          ro_positive Q e o S → RadialLe Q e o S T →
          ∃ l u, EntropyBand Q e o B R l u ∧ IntrinsicSum Q B B u ∧
            ro_less Q e o S i ∧ ro_less Q e o i l ∧ RadialLe Q e o l u ∧ ro_less Q e o u d ∧
            ∀ a b, EntropyBand Q e o B R a b → ro_less Q e o a d ∧ ro_less Q e o S b := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pc := ro_times w pr pr four
  have er := roc_next w two
  have ec := ro_trans w er ((ro_dilate w pr (am_one_right w (ad_axis w four)) four).mp er)
  intro d pd
  obtain ⟨p,pp,cp,_⟩ := thermal_divide w pc pd
  obtain ⟨T,x,W,q,A,G,N,pt,geo⟩ := thermal_scalar_modes w kc lp two three pp
  have rp := am_star_axis w (ro_self w pp.1)
  have lt := (ro_dilate w pp (am_one_right w rp) (aq_comm w cp rp)).mp ec
  refine ⟨T,x,W,p,q,A,G,N,pt,ro_trans w (thermal_cold_temperature w two three geo pt) lt,
    geo,cp,?_⟩
  intro S y z i j B H R other ps st
  have ip := (thermal_mode_radius_order w two other geo).2.2.mpr st
  obtain ⟨l,u,band,bb,il,lu,all⟩ := thermal_cold_interval w two three other ps
  obtain ⟨v,ci,uv,si⟩ := thermal_cold_scale w two three four other ps bb
  have ud := thermal_strict_weak w uv (thermal_le_scale w pc.1 ip ci cp)
  refine ⟨l,u,band,bb,si,il,lu,ud,?_⟩
  intro a b seen
  obtain ⟨au,ib⟩ := all a b seen
  exact ⟨thermal_le_lt w au ud,ro_trans w si ib⟩

#print axioms thermal_cold_control
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
