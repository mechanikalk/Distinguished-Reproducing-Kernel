import ThermalWidthUnits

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

/-- The shell itself supplies a common positive coordinate. Its
    square is spread and its cube is the normalized amplitude. -/
theorem thermal_root (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j) (px : Amplitude Q e o K x o p) :
    ∃ u, ro_positive Q e o u ∧ am_mul Q e o h p u ∧
      am_mul Q e o u u t ∧ am_mul Q e o u t p := by
  obtain ⟨ht,hh,_,_⟩ := thermal_coefficients w k' l' row
  obtain ⟨pp,g,pg,gd⟩ := (thermal_amplitude w k' row.2.2.1).2 p px
  obtain ⟨z,gc,_⟩ := am_total w (ad_axis w gd) c
  have gt := am_move w gc am_refl am_refl
    (am_rev (am_assoc w gd row.2.2.2.1 am_one_left gc))
  obtain ⟨u,hp,_⟩ := am_total w (ad_axis w ht) p
  have uq := aq_quad w hh pg hp hp (aq_comm w gt (am_closed w hh (ad_axis w hh)))
  obtain ⟨v,ut,_⟩ := am_total w (ad_axis w uq) t
  have pu := am_assoc w (am_reverse w ht) hp am_one_left (aq_comm w ut (ad_axis w (am_reverse w ht)))
  exact ⟨u,ro_times w (compact_positive w row.1) pp hp,hp,uq,
    am_move w ut am_refl am_refl (am_rev pu)⟩

/-- Read the two weighted diagonal entries at the same point.
    Multiplication clears the lower exponents, even if they
    exceed the upper exponent. -/
theorem thermal_channels (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (jn : IntrinsicSum Q j n m)
    (sa : am_mul Q e o s a i) (step : WeightedStep Q e o K L a b x y q R S V) :
    IntrinsicSum Q S V R ∧ ∃ u T A B C, ro_positive Q e o u ∧
      rpow_at Q e o u n T ∧ IntrinsicSum Q T q e ∧
      rpow_at Q e o u i A ∧ rpow_at Q e o u j B ∧ rpow_at Q e o u m C ∧
      am_mul Q e o R C A ∧ am_mul Q e o S B A := by
  obtain ⟨h,t,d,c,g,H,T,E,U,J,p,z,v,rx,ry,px,_,rd,_,tb,_,_,_,pa,ve,vc,vj⟩ := step
  obtain ⟨u,pu,_,uq,ut⟩ := thermal_root w k' l' rx px
  obtain ⟨ht,hh,hc,cj⟩ := thermal_coefficients w k' l' ry
  obtain ⟨_,_,_,_,_,_,_,qt,_⟩ := zonal_origin w rd
  have u2 := rpow_succ (rpow_one w (ad_axis w uq)) two uq
  have u3 := rpow_succ u2 three ut
  have rb : am_mul Q e o r b n := by
    obtain ⟨w',rw,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ (count_one w) two))) b
    exact am_move w rw am_refl am_refl ((an_group w).single
      (ad_right w (an_group w) two am_one_left am_one_left rw) bb)
  have un := thermal_iterate w u2 tb rb
  have ui := thermal_iterate w u3 pa sa
  obtain ⟨B,tt,_⟩ := am_total w (rpow_axis w tb) T
  obtain ⟨C,bt,_⟩ := am_total w (am_closed w tt (rpow_axis w tb)) T
  have ub := aq_quad w ht ht hh tt am_one_left
  have ec := aq_quad w ub ht (aq_comm w hc (ad_axis w ub)) bt am_one_left
  exact ⟨ag_distrib w cj vc vj ve,u,T,v,B,C,pu,un,an_swap w qt,ui,rpow_add w un un nn tt,
    rpow_add w (rpow_add w un un nn tt) un jn bt,
    am_compose w ve ec (am_one_right w (rpow_axis w pa)),
    am_compose w vc ub (am_one_right w (rpow_axis w pa))⟩

/-- The origin is an actual identity step for all the counts. -/
theorem thermal_null_step (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) :
    WeightedStep Q e o K L a b o o o e e o := by
  obtain ⟨row,px⟩ := thermal_identity w k' l'
  have eq : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
  have read := (zonal_coordinate (sign:=true) w (ap_zero w o) am_refl eq).mpr
    ⟨am_one_live w,an_swap w eq,am_one_left,am_one_left⟩
  have id := rpow_unit w cb
  exact ⟨e,e,e,e,o,e,e,e,e,o,e,e,e,row,row,px,px,read,id,id,id,id,id,rpow_unit w ca,
    am_one_left,am_one_left,am_one_left⟩

/-- A vanishing transfer would make the repeated diagonal a unit,
    which is impossible away from the origin for a positive count. -/
theorem thermal_live_step (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nb : ¬ SameRow Q b o) (nx : ¬ SameRow Q x o)
    (step : WeightedStep Q e o K L a b x y q R S V) : ¬ SameRow Q V o := by
  obtain ⟨h,t,d,c,g,H,T,E,U,J,p,z,v,rx,ry,px,_,_,_,_,db,_,_,pa,_,_,vj⟩ := step
  have ed := rpow_above w (thermal_above w k' nx rx.2.2.1) db nb
  have pp := ((thermal_amplitude w k' rx.2.2.1).2 p px).1
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' ry
  have ph := compact_positive w ry.1
  have pc := ro_times w ph ph hh
  intro vo
  have jo := ((am_zero w vj).mp vo).resolve_left (rpow_positive w pp pa).2
  have ce := (rc_add_zero w jo).mp cj
  have ch := aq_comm w hc (am_closed w hh (ad_axis w hh))
  have eh := (am_cancel w pc.2 (am_one_right w (ad_axis w ch)) ch).mpr ce
  exact ro_strict w ed (am_trans (am_congr w am_one_left hh eh eh) ce)

#print axioms thermal_root
#print axioms thermal_channels
#print axioms thermal_null_step
#print axioms thermal_live_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
