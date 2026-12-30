import ThermalSpreadReport
import ThermalSpreadTrial
import ThermalMassRadii

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- When the first squared radii agree, agreement propagates
    through both measured forms to the individual raw energies. -/
theorem thermal_spread_energy_same (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ∃ y b c d F H R I, ModeGeometry Q e o K L r s T y b c d F H R ∧
      SameRow Q c m ∧ IntrinsicSum Q y b I ∧ am_mul Q e o T I D)
    (other : ∃ y b c d F H R I, ModeGeometry Q e o K L r s S y b c d F H R ∧
      SameRow Q c p ∧ IntrinsicSum Q y b I ∧ am_mul Q e o S I C)
    (mp : SameRow Q m p) : SameRow Q D C := by
  obtain ⟨_,_,_,_,_,_,_,_,hot,im,xw,ti⟩ := first
  obtain ⟨_,_,_,_,_,_,_,_,cold,jp,yz,si⟩ := other
  have st := (thermal_mode_radius_order w two hot cold).2.1.mp
    (am_trans im (am_trans mp (am_rev jp)))
  obtain ⟨ij,ab⟩ := thermal_second_same w two three hot cold st
  obtain ⟨ei,ea,_⟩ := thermal_geometry_read w hot
  obtain ⟨ej,eb,_⟩ := thermal_geometry_read w cold
  have xy := (an_group w).single ((ag_rows w am_refl ij am_refl).mp ei) ej
  have wz := (an_group w).single ((ag_rows w am_refl ab am_refl).mp ea) eb
  exact am_congr w ti si st ((an_group w).single ((ag_rows w xy wz am_refl).mp xw) yz)

/-- Test every pair of trial weights, including the case of equal
    radii. Even in that case the raw energy reading is forced. -/
theorem thermal_spread_fixed (w : rw_marked Q e o f M D₀ P)
    (uv : IntrinsicSum Q u v e) (um : am_mul Q e o u m v) (vp : am_mul Q e o v p u)
    (equal : SameRow Q m p → SameRow Q D C) (mix : SpreadMix Q e o u v D C E) :
    ∀ a b, IntrinsicSum Q a b e →
      (SpreadMix Q e o a b m p e ↔
        (SameRow Q m p ∧ Aligned Q e a) ∨ (SameRow Q a u ∧ SameRow Q b v)) ∧
      (SpreadMix Q e o a b m p e → ∀ Y, SpreadMix Q e o a b D C Y ↔ SameRow Q Y E) := by
  intro a b ab
  have test := thermal_spread_rows w uv um vp ab
  refine ⟨test,?_⟩
  intro hit Y
  obtain ⟨i,j,ud,vc,ij⟩ := mix
  have live : Aligned Q e a := by
    obtain ⟨_,_,ax,_⟩ := hit
    exact ad_axis w ax
  rcases (thermal_spread_trial w uv um vp a b live ab).mp hit with mp|pair
  · have dc := equal mp
    have ed := thermal_spread_equal w dc uv ud vc ij
    obtain ⟨_,_,ax,by',_⟩ := hit
    constructor
    · rintro ⟨_,_,az,bz,sum⟩
      exact am_trans (thermal_spread_equal w dc ab az bz sum) (am_rev ed)
    intro ye
    obtain ⟨x,ad,_⟩ := am_total w (ad_axis w ax) D
    obtain ⟨y,bc,_⟩ := am_total w (ad_axis w by') C
    have bd := am_move w bc am_refl (am_rev dc) am_refl
    exact ⟨x,y,ad,bc,(ag_rows w am_refl am_refl (am_trans ye ed)).mpr
      (ad_right w (an_group w) ab ad bd am_one_left)⟩
  have ad := am_move w ud (am_rev pair.1) am_refl am_refl
  have bc := am_move w vc (am_rev pair.2) am_refl am_refl
  constructor
  · rintro ⟨_,_,az,bz,sum⟩
    exact (an_group w).single ((ag_rows w (am_congr w az ad am_refl am_refl)
      (am_congr w bz bc am_refl am_refl) am_refl).mp sum) ij
  exact fun ye => ⟨i,j,ad,bc,(ag_rows w am_refl am_refl ye).mpr ij⟩

#print axioms thermal_spread_energy_same
#print axioms thermal_spread_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
