import ThermalCensusComparison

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

/-- The raw measurement recognizes the entire count relation, not
    just a selected run. In addition, the measured curvature equals
    the single count plus three copies of the pair count. -/
theorem thermal_census_endpoint (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (cm : rc_count Q e o m) (xx : ap_value Q e o x x m)
    (row : ShellRow Q e o K L x h p d c j) (first : StepLoss Q e o d c Y B A F) :
    ∃ T U z, ProjectionTotals Q e o m T U ∧ rc_count Q e o T ∧ rc_count Q e o U ∧
      am_mul Q e o s U z ∧ IntrinsicSum Q T z j ∧
      (∀ t v, ProjectionTotals Q e o m t v ↔ SameRow Q t T ∧ SameRow Q v U) ∧
      ∀ t v, ProjectionTotals Q e o m t v ↔
        ∃ i l, am_mul Q e o m a i ∧ am_mul Q e o m b l ∧ IntrinsicSum Q t i F ∧ IntrinsicSum Q A l v := by
  obtain ⟨T,U,total⟩ := thermal_projection_totals w cm
  obtain ⟨_,ct,cu⟩ := thermal_totals_count w total
  have read := fun t v (part : ProjectionTotals Q e o m t v) =>
    thermal_census_prefix w kc lp two three eu sy rb ra sb part x h p d c j A F xx row first
  obtain ⟨i,l,ma,mb,ti,al⟩ := read T U total
  have only : ∀ t v, (∃ p q, am_mul Q e o m a p ∧ am_mul Q e o m b q ∧
      IntrinsicSum Q t p F ∧ IntrinsicSum Q A q v) → SameRow Q t T ∧ SameRow Q v U := by
    rintro t v ⟨p,q,mp,mq,tp,av⟩
    have t' := (ag_rows w am_refl (am_congr w mp ma am_refl am_refl) am_refl).mp tp
    have a' := (ag_rows w am_refl (am_congr w mq mb am_refl am_refl) am_refl).mp av
    exact ⟨(an_group w).cancel (an_swap w t') (an_swap w ti) am_refl,(an_group w).single a' al⟩
  have move := fun t v (eq : SameRow Q t T ∧ SameRow Q v U) =>
    thermal_totals_move w total (am_rev eq.1) (am_rev eq.2)
  obtain ⟨_,_,_,_,sa,fg⟩ := thermal_raw_equations w three eu sy rb
    (thermal_coefficients w kc lp row).2.2.2 first
  obtain ⟨_,ms,_⟩ := am_total w (ad_axis w ma) s
  obtain ⟨_,sl,_⟩ := am_total w (ad_axis w sb) l
  have si := am_move w sl am_refl am_refl
    (am_rev (am_assoc w (aq_comm w ms (ad_axis w sb)) mb (am_compose w ms sb ma) sl))
  obtain ⟨z,su,_⟩ := am_total w (ad_axis w sb) U
  have tz := az_rotate w ti (an_swap w (ag_distrib w al sa si su)) fg
  exact ⟨T,U,z,total,ct,cu,su,tz,fun t v => ⟨fun tot => only t v (read t v tot),move t v⟩,
    fun t v => ⟨read t v,fun out => move t v (only t v out)⟩⟩

#print axioms thermal_census_endpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
