import ThermalRatioGap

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

/-- Isolate one residual in two readings of a composed shell.
    Here W bounds the transported first term and T bounds the
    whole. The equations rp+2d=1 and p=r+d use exactly T>2W. -/
theorem thermal_residual_order (w : rw_marked Q e o f M D P)
    (pr : ro_positive Q e o r) (pd : ro_positive Q e o d)
    (rd : IntrinsicSum Q r d p) (rp : am_mul Q e o r p i)
    (dd : IntrinsicSum Q d d g) (ig : IntrinsicSum Q i g e)
    (ww : IntrinsicSum Q W W h) (ht : ro_less Q e o h T)
    (pw : am_mul Q e o p W m) (pt : am_mul Q e o p T n)
    (mj : ro_less Q e o m j) (kw : RadialLe Q e o k W)
    (ct : RadialLe Q e o C T) (ny : ro_less Q e o n Y)
    (ja : IntrinsicSum Q j a C) (kb : IntrinsicSum Q k b Y)
    (ra : am_mul Q e o r a l) : ro_less Q e o l b := by
  have add := (an_group w).reversible.toProbeSum.total
  have rr := ad_axis w rp
  have rt := am_star_axis w (ro_self w pd.1)
  obtain ⟨u,rm,_⟩ := am_total w rr m
  obtain ⟨v,rj,_⟩ := am_total w rr j
  obtain ⟨x,rc,_⟩ := am_total w rr C
  obtain ⟨y,rz,_⟩ := am_total w rr T
  obtain ⟨s,dw,_⟩ := am_total w rt W
  obtain ⟨z,dh,_⟩ := am_total w rt h
  obtain ⟨t,dt,_⟩ := am_total w rt T
  obtain ⟨q,gq,_⟩ := am_total w (am_star_axis w (ro_self w (ro_rise w pd.1 pd dd).1)) W
  have gw := am_move w gq am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) dd dw dw gq) (ag_distrib w ww dw dw dh))
  have uz := ad_right w (an_group w) ig (am_compose w rp pw rm) gw am_one_left
  have yt := ad_right w (an_group w) rd rz dt pt
  obtain ⟨A,vz⟩ := add v z
  have ka := thermal_le_lt w kw ((thermal_translate w (an_swap w uz)
    (an_swap w vz)).mp ((ro_dilate w pr rm rj).mp mj))
  obtain ⟨B,xz⟩ := add x z
  obtain ⟨F,yz⟩ := add y z
  have bf := thermal_le_add w (thermal_le_scale w pr.1 ct rc rz)
    (thermal_le_same w am_refl) xz yz
  have fy := (thermal_translate w yz yt).mp ((ro_dilate w pd dh dt).mp ht)
  have by' := ro_trans w (thermal_le_lt w bf fy) ny
  have al := az_rotate w (an_swap w (ag_distrib w ja rj ra rc)) vz xz
  obtain ⟨G,kl⟩ := add k l
  have gb := (thermal_translate w (an_swap w kl) al).mp ka
  exact (thermal_translate w kl kb).mpr (ro_trans w gb by')

#print axioms thermal_residual_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
