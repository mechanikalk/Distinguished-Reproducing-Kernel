import ThermalNormalShift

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

/-- Values at the origin pair and at any different positive
    ratio determine both coefficients of a normalized quadratic.
    The complementary shifts c and d are both nonzero here. -/
theorem thermal_normal_unique (w : rw_marked Q e o f M D P)
    (nc : ¬ SameRow Q c o) (nd : ¬ SameRow Q d o)
    (cd : IntrinsicSum Q c d e)
    (endpt : ShiftFit Q e o e A G N) (fit : ShiftFit Q e o d A G F) :
    ∀ a b, ShiftFit Q e o e a b N ∧ ShiftFit Q e o d a b F ↔
      SameRow Q a A ∧ SameRow Q b G := by
  intro a b
  constructor
  · rintro ⟨first,second⟩
    obtain ⟨p,q,t,eb,eg,ap,ag⟩ := thermal_fit_sum w (am_one_live w) first endpt
    have ab := (ag_rows w am_refl (am_congr w eb am_one_left am_refl am_refl) am_refl).mp ap
    have sum := (ag_rows w am_refl (am_congr w eg am_one_left am_refl am_refl) am_refl).mp ag
    obtain ⟨i,j,u,db,dg,ai,aj⟩ := thermal_fit_sum w nd second fit
    have rc := az_diff_axis w (ad_axis w db) am_unit (an_swap w cd)
    obtain ⟨l,cb,_⟩ := am_total w rc b
    obtain ⟨m,cg,_⟩ := am_total w rc G
    have ul := thermal_regroup w ai (ad_right w (an_group w) (an_swap w cd) db cb am_one_left) ab
    have um := thermal_regroup w aj (ad_right w (an_group w) (an_swap w cd) dg cg am_one_left) sum
    have bg := (am_cancel w nc cb cg).mpr ((an_group w).cancel ul um am_refl)
    exact ⟨(an_group w).cancel ((ag_rows w bg am_refl am_refl).mp (an_swap w ab))
      (an_swap w sum) am_refl,bg⟩
  rintro ⟨ae,bg⟩
  have move : ∀ {v t}, ShiftFit Q e o v A G t → ShiftFit Q e o v a b t := by
    rintro v t ⟨p,q,z,vn,ep,vq,ez⟩
    exact ⟨p,q,z,am_move w vn am_refl (am_rev bg) am_refl,
      (ag_rows w ae am_refl am_refl).mpr ep,vq,ez⟩
  exact ⟨move endpt,move fit⟩

/-- Compare the changes of an additive reading A and its
    T-scaled reading. The identity is exact for finite changes. -/
theorem thermal_scaled_change (w : rw_marked Q e o f M D P)
    (ct : am_mul Q e o c T S) (cd : IntrinsicSum Q c d e)
    (dc : am_mul Q e o d C u) (bu : IntrinsicSum Q B u A)
    (ta : am_mul Q e o T A U) (sb : am_mul Q e o S B V)
    (cb : IntrinsicSum Q C B J) :
    ∃ h g, IntrinsicSum Q S h T ∧ am_mul Q e o h J g ∧ IntrinsicSum Q V g U := by
  obtain ⟨h,dt,_⟩ := am_total w (ad_axis w dc) T
  have sh := ad_right w (an_group w) cd ct dt am_one_left
  have rt := ad_axis w ta
  have ht := aq_comm w dt rt
  have rh := am_closed w dt rt
  obtain ⟨g,hj,_⟩ := am_total w rh J
  obtain ⟨p,hb,_⟩ := am_total w rh B
  obtain ⟨q,hc,_⟩ := am_total w rh C
  obtain ⟨z,tb,_⟩ := am_total w rt B
  have vp := ad_right w (an_group w) sh sb hb tb
  have pq := ag_distrib w (an_swap w cb) hb hc hj
  have zq := ag_distrib w bu tb (thermal_reassociate w ht dc hc) ta
  exact ⟨h,g,sh,hj,az_rotate w vp pq zq⟩

#print axioms thermal_normal_unique
#print axioms thermal_scaled_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
