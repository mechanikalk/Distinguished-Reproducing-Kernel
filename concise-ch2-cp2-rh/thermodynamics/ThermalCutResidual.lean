import ThermalCutFactors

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

/-- The window on one step and its square forces a positive
    lower report. Use R<2z and 4U<D, where z is the square
    of the amplitude factor and U,D are the two raw readings. -/
theorem thermal_cut_residual (w : rw_marked Q e o f M D P)
    (er : RadialLe Q e o e R) (pr : ro_positive Q e o R) (pz : ro_positive Q e o z)
    (zz : IntrinsicSum Q z z h) (rh : ro_less Q e o R h)
    (pu : ro_positive Q e o U) (uu : IntrinsicSum Q U U a)
    (aa : IntrinsicSum Q a a b) (bd : ro_less Q e o b d)
    (zd : am_mul Q e o z d l) (lc : RadialLe Q e o l C) (au : RadialLe Q e o A U)
    (ra : am_mul Q e o R A m) (mn : IntrinsicSum Q m n g)
    (ag : IntrinsicSum Q A g C) :
    ro_positive Q e o n := by
  have ar := ad_axis w ra
  have az := ad_axis w zd
  have ru := am_star_axis w (ro_self w pu.1)
  obtain ⟨x,rx,_⟩ := am_total w ar U
  obtain ⟨y,zy,_⟩ := am_total w az U
  obtain ⟨p,za,_⟩ := am_total w az a
  obtain ⟨q,zb,_⟩ := am_total w az b
  have pp := ag_distrib w aa za za zb
  have yp := ag_distrib w uu zy zy za
  obtain ⟨k,hk,_⟩ := am_total w ru h
  have hp := am_move w hk am_refl am_refl
    ((an_group w).single (ag_distrib w zz (aq_comm w zy ru) (aq_comm w zy ru) hk) yp)
  have ux := thermal_le_scale w pu.1 er (am_one_right w ru) (aq_comm w rx ru)
  have xp := (ro_dilate w pu (aq_comm w rx ru) hp).mp rh
  have ap := thermal_le_lt w (thermal_le_trans w au ux) xp
  have mp := thermal_le_lt w (thermal_le_scale w pr.1 au ra rx) xp
  obtain ⟨t,at'⟩ := (an_group w).reversible.toProbeSum.total A m
  have tc := thermal_strict_weak w
    (ro_trans w (thermal_add_lt w ap mp at' pp) ((ro_dilate w pz zb zd).mp bd)) lc
  have mg := (thermal_translate w at' ag).mpr tc
  exact (ro_pos_iff w).mpr ((thermal_translate w ((rc_add_zero w am_refl).mpr am_refl) mn).mpr mg)

#print axioms thermal_cut_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
