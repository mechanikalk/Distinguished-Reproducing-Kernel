import ThermalProjectionTotals
import ThermalShellStepCounts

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

/-- Read the whole prefix of projections from one pair of raw
    measurements at its endpoint. This induction counts observations
    before using any formula for their cumulative weight. -/
theorem thermal_census_prefix (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (total : ProjectionTotals Q e o m T U) :
    ∀ x h p d c j A F, ap_value Q e o x x m → ShellRow Q e o K L x h p d c j →
      StepLoss Q e o d c Y B A F →
      ∃ i v, am_mul Q e o m a i ∧ am_mul Q e o m b v ∧
        IntrinsicSum Q T i F ∧ IntrinsicSum Q A v U := by
  let read := fun m T U => ∀ x h p d c j A F, ap_value Q e o x x m →
    ShellRow Q e o K L x h p d c j → StepLoss Q e o d c Y B A F →
      ∃ i v, am_mul Q e o m a i ∧ am_mul Q e o m b v ∧
        IntrinsicSum Q T i F ∧ IntrinsicSum Q A v U
  suffices all : rc_count Q e o m ∧ read m T U from all.2
  refine total (fun m T U => rc_count Q e o m ∧ read m T U) ?_ ?_
  · intro l k z lo ko zo
    have cl : rc_count Q e o l := rc_null lo
    refine ⟨cl,?_⟩
    intro x h p d c j A F xx row loss
    obtain ⟨_,_,_,_,_,only,at0,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
    obtain ⟨aa,ff⟩ := only _ _ loss
    obtain ⟨ao,fo⟩ := at0 ((ah_anisotropic w xx).mp lo)
    have rl := am_star_axis w (rc_self w cl)
    obtain ⟨i,la,_⟩ := am_total w rl a
    obtain ⟨v,lb,_⟩ := am_total w rl b
    exact ⟨i,v,la,lb,(rc_add_zero w ((am_zero w la).mpr (.inl lo))).mpr
      (am_trans ko (am_rev (am_trans ff fo))),
      (rc_add_zero w ((am_zero w lb).mpr (.inl lo))).mpr (am_trans (am_trans aa ao) (am_rev zo))⟩
  rintro l k t z g R V W ⟨cl,prior⟩ lk census tg zr
  have ck := rc_succ cl lk
  refine ⟨ck,?_⟩
  intro y H q E C J G N yy next last
  obtain ⟨x,p,d,c,j,xx,row⟩ := thermal_curve_at w kc lp (roc_nonnegative w cl) (an_swap w lk)
  obtain ⟨_,A,F,_,first,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
  obtain ⟨i,v,la,lb,ti,av⟩ := prior x k p d c j A F xx row first
  have he := an_swap w ((shell_equations (m:=o) w yy).1.mp next.1)
  obtain ⟨⟨h,ka,fh⟩,⟨D',_,measure,ad⟩,loss,_⟩ :=
    thermal_shell_step_counts w kc lp two three eu sy rb ra sb row next first last he
  have db := (loss D').mp measure
  obtain ⟨_,kk,_⟩ := thermal_coefficients w kc lp row
  obtain ⟨gk,rc⟩ := (thermal_census_shape w cl (an_swap w lk) kk).mp census
  have tv := (ag_rows w am_refl gk am_refl).mp tg
  have zw := (ag_rows w am_refl rc am_refl).mp zr
  have rk := am_star_axis w (rc_self w ck)
  obtain ⟨i',ki,_⟩ := am_total w rk a
  obtain ⟨v',kv,_⟩ := am_total w rk b
  have ia := ad_right w (an_group w) lk la am_one_left ki
  have vb := ad_right w (an_group w) lk lb am_one_left kv
  exact ⟨i',v',ki,kv,raq_medial w ti ka tv ia fh,raq_medial w av db ad vb zw⟩

#print axioms thermal_census_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
