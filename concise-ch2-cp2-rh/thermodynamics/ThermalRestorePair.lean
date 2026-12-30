import ThermalRestoreUnit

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

/-- Restore one copy of T/S on each mode. The raw product is
    the normalized quotient times (T/S)². Its endpoints use the
    same measured displacement as the normalized comparison. -/
theorem thermal_restore_pair (w : rw_marked Q e o f M D P)
    (sh : IntrinsicSum Q S h T) (sc : am_mul Q e o S C T)
    (factor : ∃ x, hs_pair Q e o true e x e x C)
    (one : RadialCell Q e o X₁ A₁ B₁) (two : RadialCell Q e o X₂ A₂ B₂)
    (prod : am_mul Q e o X₁ X₂ F) (aa : IntrinsicSum Q A₁ A₂ a) (bb : IntrinsicSum Q B₁ B₂ b)
    (sa : am_mul Q e o S a l) (tb : am_mul Q e o T b u)
    (hh : IntrinsicSum Q h h k) :
    ∃ Z N q r p v, am_mul Q e o C C Z ∧ am_mul Q e o Z F N ∧ RadialBand Q e o N q r ∧
      am_mul Q e o T q p ∧ am_mul Q e o S r v ∧
      IntrinsicSum Q l k p ∧ IntrinsicSum Q u k v := by
  obtain ⟨G₁,q₁,r₁,l₁,u₁,p₁,v₁,cx,cell,sa₁,tb₁,tq₁,sr₁,hl₁,hu₁⟩ :=
    thermal_restore_unit w sh sc factor one
  obtain ⟨G₂,q₂,r₂,l₂,u₂,p₂,v₂,cy,next,sa₂,tb₂,tq₂,sr₂,hl₂,hu₂⟩ :=
    thermal_restore_unit w sh sc factor two
  obtain ⟨Z,cc,_⟩ := am_total w (ad_axis w cx) C
  obtain ⟨N,gg,_⟩ := am_total w (am_star_axis w (ro_self w (thermal_cell_read w cell).1.1)) G₂
  obtain ⟨q,qq⟩ := (an_group w).reversible.toProbeSum.total q₁ q₂
  obtain ⟨r,rr⟩ := (an_group w).reversible.toProbeSum.total r₁ r₂
  obtain ⟨p,tq,_⟩ := am_total w (ad_axis w tb) q
  obtain ⟨v,sr,_⟩ := am_total w (ad_axis w sa) r
  have lk := raq_medial w hl₁ hl₂ hh (ag_distrib w aa sa₁ sa₂ sa) (ag_distrib w qq tq₁ tq₂ tq)
  have uk := raq_medial w hu₁ hu₂ hh (ag_distrib w bb tb₁ tb₂ tb) (ag_distrib w rr sr₁ sr₂ sr)
  exact ⟨Z,N,q,r,p,v,cc,aq_quad w cx cy cc prod gg,
    thermal_band_join (thermal_band_point w cell) (thermal_band_point w next) gg qq rr,
    tq,sr,an_swap w lk,an_swap w uk⟩

/-- The same two restored units contribute twice the parameter
    step to the change in the original scaled sum. -/
theorem thermal_raw_change (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (sh : IntrinsicSum Q S h T) (hh : IntrinsicSum Q h h k)
    (ta : am_mul Q e o T A U) (sb : am_mul Q e o S B V) (vg : IntrinsicSum Q V g U)
    (gk : IntrinsicSum Q g k G) :
    ∃ E F i j, IntrinsicSum Q r A E ∧ IntrinsicSum Q r B F ∧
      am_mul Q e o T E i ∧ am_mul Q e o S F j ∧ IntrinsicSum Q j G i := by
  obtain ⟨E,ra⟩ := (an_group w).reversible.toProbeSum.total r A
  obtain ⟨F,rb⟩ := (an_group w).reversible.toProbeSum.total r B
  obtain ⟨i,te,_⟩ := am_total w (ad_axis w ta) E
  obtain ⟨j,sf,_⟩ := am_total w (ad_axis w sb) F
  obtain ⟨p,tr,_⟩ := am_total w (ad_axis w ta) r
  obtain ⟨q,sr,_⟩ := am_total w (ad_axis w sb) r
  have se := am_one_right w (ad_axis w sb)
  have ae := am_one_right w (ad_axis w ta)
  have qk := raq_medial w sh sh (ag_distrib w two se se sr) hh (ag_distrib w two ae ae tr)
  exact ⟨E,F,i,j,ra,rb,te,sf,raq_medial w vg qk (an_swap w (ag_distrib w rb sr sb sf))
    gk (an_swap w (ag_distrib w ra tr ta te))⟩

#print axioms thermal_restore_pair
#print axioms thermal_raw_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
