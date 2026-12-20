import ThermalProjectionCensus
import ThermalMultiplier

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

/-- Counting single and paired projection reports recovers the same
    weights independently of the second forms or the energy test.
    This comparison still separates the weights when m=p. -/
theorem thermal_spread_census (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (uv : IntrinsicSum Q u v e) (um : am_mul Q e o u m v) :
    ∃ h R t, ProjectionCensus Q e o m h R ∧ IntrinsicSum Q e m h ∧
      am_mul Q e o h h R ∧ am_mul Q e o m h t ∧ IntrinsicSum Q h t R ∧
      am_mul Q e o u R h ∧ am_mul Q e o v R t ∧
      ∀ a b, IntrinsicSum Q a b e →
        ((∃ H W, ProjectionCensus Q e o m H W ∧ am_mul Q e o a W H) ↔
         SameRow Q a u ∧ SameRow Q b v) := by
  obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
  have me := an_swap w em
  have ph := ro_rise w (roc_nonnegative w cm) (ro_unit w) me
  have rh := am_star_axis w (ro_self w ph.1)
  have rm := am_star_axis w (rc_self w cm)
  obtain ⟨R,hh,_⟩ := am_total w rh h
  obtain ⟨t,mh,_⟩ := am_total w rm h
  have ht := ad_right w (an_group w) em am_one_left mh hh
  obtain ⟨a,ua,_⟩ := am_total w (ad_axis w um) h
  have uh := am_move w ua am_refl am_refl ((an_group w).single
    (ag_distrib w em (am_one_right w (ad_axis w um)) um ua) uv)
  have ur := thermal_reassociate w uh hh am_one_left
  have ch := rc_succ cm me
  have rt := am_closed w um rm
  obtain ⟨_,vt,_⟩ := am_total w rt R
  have vr := am_move w vt am_refl am_refl ((an_group w).cancel
    (ad_right w (an_group w) uv ur vt am_one_left) ht am_refl)
  have grid : ProjectionCensus Q e o m h R := (thermal_census_shape w cm em hh).mpr ⟨am_refl,am_refl⟩
  refine ⟨h,R,t,grid,em,hh,mh,ht,ur,vr,?_⟩
  intro i j ij
  constructor
  · rintro ⟨H,W,other,iw⟩
    obtain ⟨Hh,Wr⟩ := (thermal_census_shape w cm em hh).mp other
    have rr := am_star_axis w (rc_self w (count_mul w ch ch hh))
    have ir := am_move w iw am_refl Wr Hh
    have iu := (am_cancel w (ro_times w ph ph hh).2
      (aq_comm w ir rr) (aq_comm w ur rr)).mpr am_refl
    exact ⟨iu,(an_group w).cancel ((ag_rows w iu am_refl am_refl).mp ij) uv am_refl⟩
  rintro ⟨iu,_⟩
  exact ⟨h,R,grid,am_move w ur (am_rev iu) am_refl am_refl⟩

#print axioms thermal_spread_census
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
