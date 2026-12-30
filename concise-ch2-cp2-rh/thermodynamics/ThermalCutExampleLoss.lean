import ThermalCutExampleStep
import ThermalChannelReports
import ThermalRawPolynomial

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

/-- For the trial totals −1/2 and −1 the lower report F is
    H−1 and the difference satisfies 2A=F². Compare it to the
    raw measurement on exactly that shell, obtaining (2H+1)A=3U. -/
theorem thermal_cut_example_loss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (ph : ro_positive Q e o H) (hh : am_mul Q e o H H C)
    (hc : am_mul Q e o H C E) (cj : IntrinsicSum Q C J E)
    (raw : StepLoss Q e o E C G W U N)
    (hit : TotalReport Q e o W u C H I F) (af : IntrinsicSum Q A F I) :
    IntrinsicSum Q e F H ∧ ∃ t b z g, am_mul Q e o F F t ∧ am_mul Q e o r A t ∧
      IntrinsicSum Q H e b ∧ IntrinsicSum Q H b z ∧ am_mul Q e o z A g ∧ am_mul Q e o s U g := by
  obtain ⟨⟨x,cw,xi⟩,⟨y,hu,yf⟩⟩ := hit
  obtain ⟨f',ef,eh⟩ := thermal_raw_mode w eu am_one_left hu yf
  have eF := (ag_rows w am_refl (am_congr w ef am_one_left am_refl am_refl) am_refl).mp eh
  obtain ⟨l,ri,el⟩ := thermal_raw_mode w eu rw cw xi
  obtain ⟨p,g,rn,ep,su,ng⟩ := thermal_raw_equations w three eu sg rw cj raw
  obtain ⟨b,z,t,m,he,hb,bf,ff,zt,rg⟩ := thermal_raw_polynomial w ph two eF hh hc cj rn ep ng
  have lp := (an_group w).cancel el ep am_refl
  have rf := thermal_regroup w two eF (an_swap w he)
  obtain ⟨a',ra,_⟩ := am_total w (ad_axis w rw) A
  obtain ⟨k,rk,_⟩ := am_total w (ad_axis w rw) F
  have kt := ad_right w (an_group w) rf rk ff bf
  have ka := ag_distrib w (an_swap w af) rk ra (am_move w ri am_refl am_refl lp)
  have rt := am_move w ra am_refl am_refl ((an_group w).cancel ka kt am_refl)
  obtain ⟨j,zj,_⟩ := am_total w (ad_axis w zt) A
  have rj := raq_cross w zj rt zt
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have jg := (am_cancel w pr.2 rj rg).mpr am_refl
  exact ⟨eF,t,b,z,g,ff,rt,he,hb,am_move w zj am_refl am_refl jg,su⟩

#print axioms thermal_cut_example_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
