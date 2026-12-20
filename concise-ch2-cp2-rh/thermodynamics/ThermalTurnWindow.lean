import ThermalTurnNorm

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

/-- With g = 1 + z + z*, expansion gives
    2g + 4h = 1 + N(1 + 2z). Therefore 8h ≤ 1 implies 4g ≥ 1. -/
theorem thermal_turn_lower (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (rr : am_mul Q e o r r B)
    (zy : am_star Q e o z y) (zh : am_mul Q e o z y h)
    (Bh : am_mul Q e o B h H) (HH : IntrinsicSum Q H H V) (low : RadialLe Q e o V e)
    (zs : IntrinsicSum Q z y s) (es : IntrinsicSum Q e s g) :
    ∃ v, ro_positive Q e o g ∧ am_mul Q e o B g v ∧ RadialLe Q e o e v := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨X₁,zz⟩ := add z z
  obtain ⟨X₂,yy⟩ := add y y
  obtain ⟨p,ep⟩ := add e X₁
  obtain ⟨q,eq⟩ := add e X₂
  have pq := ap_star_add w (ro_self w (ro_unit w).1) (ap_star_add w zy zy zz yy) ep eq
  have prod := aq_quad w rr zh ((ri_double w two).mpr zz) ((ri_double w two).mpr yy) Bh
  obtain ⟨m,pm,_⟩ := am_total w (am_star_axis w pq) q
  have nm := ro_diag w (hs_pair_product w (am_star_rev w pq) pm)
  obtain ⟨d,gg⟩ := add g g
  obtain ⟨l,ss⟩ := add s s
  have sum := raq_medial w two (raq_medial w zs zs zz yy ss) ep eq
    (raq_medial w es es two ss gg)
  obtain ⟨u,me⟩ := add m e
  have dh := norm_difference w ep eq pm am_one_left sum am_one_left me prod
  obtain ⟨v,dd⟩ := add d d
  obtain ⟨i,uu⟩ := add u u
  obtain ⟨b,ev⟩ := add e v
  have eu : RadialLe Q e o e u := ⟨m,nm,an_swap w me⟩
  have ib := thermal_le_add w (thermal_le_same w am_refl) low
    (raq_medial w dh dh dd HH uu) (an_swap w ev)
  have bound := thermal_le_cancel w two ev (thermal_le_trans w (thermal_le_add w eu eu two uu) ib)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pb := ro_times w pr pr rr
  have bg := am_compose w rr ((ri_double w two).mpr gg) ((ri_double w two).mpr dd)
  have pos := thermal_strict_weak w ((ro_pos_iff w).mp (ro_unit w)) bound
  exact ⟨v,(ro_pos_iff w).mpr ((ro_dilate w pb (am_zero_right w (ad_axis w bg)) bg).mpr pos),
    bg,bound⟩

/-- The expansion of N(z − 1) gives z + z* ≤ 1 + h.
    The expansion of N(1 + z) then gives the bound by four. -/
theorem thermal_turn_upper (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (four : IntrinsicSum Q r r B)
    (zy : am_star Q e o z y) (zh : am_mul Q e o z y h) (he : RadialLe Q e o h e)
    (base : IntrinsicSum Q e z a) (back : IntrinsicSum Q e y b)
    (ab : am_mul Q e o a b m) : RadialLe Q e o m B := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨x,rx,xe,_⟩ := ah_subtract w (ad_axis w zh) am_unit
  obtain ⟨d,l,xl,xd⟩ := scalar_norm w rx
  obtain ⟨_,le⟩ := add l e
  have ly := (ag_rows w am_refl am_refl
    (am_star_congr w (ap_star_add w xl (ro_self w (ro_unit w).1) xe le) zy am_refl)).mp le
  obtain ⟨s,zs⟩ := add z y
  obtain ⟨u,hu⟩ := add h e
  have sd := norm_difference w (an_swap w xe) (an_swap w ly) zh am_one_left zs am_one_left hu xd
  have sr := thermal_le_trans w ⟨d,ro_diag w (norm_pair_axis w ⟨l,xl,xd⟩),sd⟩
    (thermal_le_add w he (thermal_le_same w am_refl) hu two)
  obtain ⟨t,at'⟩ := add a b
  obtain ⟨v,me⟩ := add m e
  have th := norm_difference w base back ab am_one_left at' am_one_left me zh
  have rt := raq_medial w base back two zs at'
  obtain ⟨g,es⟩ := add e s
  obtain ⟨_,gh⟩ := add g h
  have eg := az_rotate w two es rt
  have gm := group.cancel (az_rotate w eg gh th) (an_swap w me) am_refl
  have su := az_rotate w (an_swap w es) (an_swap w hu) ((ag_rows w am_refl am_refl gm).mp gh)
  exact thermal_le_add w sr (thermal_le_add w he (thermal_le_same w am_refl) hu two) su four

#print axioms thermal_turn_lower
#print axioms thermal_turn_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
