import ThermalPairedReturn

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

theorem thermal_turn_cube_le (w : rw_marked Q e o f M D P)
    (pj : ro_real_square Q e o j) (je : RadialLe Q e o j e)
    (cube : hs_cube Q e o j h) : RadialLe Q e o h e := by
  obtain ⟨_,jj,js⟩ := cube
  have unit := am_one_right w (ad_axis w jj)
  have le := thermal_le_trans w (thermal_le_scale w pj je jj unit) je
  exact thermal_le_trans w (thermal_le_scale w pj le js unit) je

/-- The sixth power has squared norm h = j³. Cubing twice j
    gives eight times h, at most one on this branch. -/
theorem thermal_turn_norm (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (rr : am_mul Q e o r r B)
    (nn : am_mul Q e o n n j) (jj : IntrinsicSum Q j j k)
    (pn : ro_real_square Q e o n) (low : RadialLe Q e o k e)
    (uu : ap_value Q e o u u n) (uc : am_mul Q e o u u c) (cube : hs_cube Q e o c z) :
    ∃ y h H V, am_star Q e o z y ∧ am_mul Q e o z y h ∧
      am_mul Q e o B h H ∧ IntrinsicSum Q H H V ∧
      RadialLe Q e o h e ∧ RadialLe Q e o V e := by
  obtain ⟨p,hup⟩ := scalar_norm w (ad_axis w uc)
  have np := ap_unique w (norm_pair_axis w hup) uu
  obtain ⟨d,us,um⟩ := hup
  have un : NormAt Q e o u n := ⟨d,us,am_move w um am_refl am_refl np⟩
  obtain ⟨q,hcq⟩ := scalar_norm w (am_closed w uc (ad_axis w uc))
  have qj := am_congr w (norm_mul w un un uc hcq) nn am_refl am_refl
  obtain ⟨x,cs,cm⟩ := hcq
  have cj : NormAt Q e o c j := ⟨x,cs,am_move w cm am_refl am_refl qj⟩
  have rz : Aligned Q e z := by
    obtain ⟨_,cc,cz⟩ := cube
    exact am_closed w cz (am_closed w cc (ad_axis w cc))
  obtain ⟨h,y,zy,zh⟩ := scalar_norm w rz
  have jh := norm_cube w cj cube ⟨y,zy,zh⟩
  have ar := ad_axis w rr
  have aB := am_closed w rr ar
  obtain ⟨E,rB,_⟩ := am_total w ar B
  obtain ⟨H,Bh,_⟩ := am_total w aB h
  obtain ⟨V,rH,_⟩ := am_total w ar H
  have kV := hs_cube_product w (show hs_cube Q e o r E from ⟨B,rr,rB⟩) jh
    ((ri_double w two).mpr jj) (am_compose w rB Bh rH)
  have pj := ro_product w pn pn nn
  exact ⟨y,h,H,V,zy,zh,Bh,(ri_double w two).mp rH,
    thermal_turn_cube_le w pj (thermal_le_trans w ⟨j,pj,jj⟩ low) jh,
    thermal_turn_cube_le w (ro_add w pj pj jj) low kV⟩

#print axioms thermal_turn_cube_le
#print axioms thermal_turn_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
