import ThermalTurnTrace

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

/-- At a square root either sign has the same square. Take one
    whose trace is nonnegative. -/
theorem thermal_turn_square (w : rw_marked Q e o f M D P) (rc : Aligned Q e c) :
    ∃ u b t, am_mul Q e o u u c ∧ am_star Q e o u b ∧
      IntrinsicSum Q u b t ∧ ro_real_square Q e o t := by
  obtain ⟨x,rx,xx⟩ := rr_root w rc
  obtain ⟨y,s,xy,xs,ps⟩ := thermal_turn_sign w rx
  rcases ps with ps|⟨t,pt,st⟩
  · exact ⟨x,y,s,xx,xy,xs,ps⟩
  obtain ⟨n,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨u,b,nx,ub,ut⟩ := thermal_turn_reverse w neg xy xs st
  exact ⟨u,b,t,aq_quad w (sign_unit w neg) xx nx nx am_one_left,ub,ut,pt.1⟩

/-- Factor z as the sixth power of a scalar u whose trace t
    is nonnegative. The excess of t squared over twice the
    squared norm is exactly the nonnegative trace of u squared. -/
theorem thermal_turn_root (w : rw_marked Q e o f M D P) (cube : hs_cube Q e o a z) :
    ∃ u c n t b d, am_mul Q e o u u c ∧ hs_cube Q e o c z ∧ ap_value Q e o u u n ∧
      am_star Q e o u b ∧ IntrinsicSum Q u b t ∧ ro_real_square Q e o t ∧
      am_mul Q e o t t d ∧ (∃ i, IntrinsicSum Q n n i ∧ RadialLe Q e o i d) := by
  have g := an_group w
  obtain ⟨c,m,q,cz,cm,cq,pq⟩ := thermal_turn_orientation w cube
  obtain ⟨u,b,t,uu,ub,ut,pt⟩ := thermal_turn_square w (am_star_axis w cm)
  have bu := am_star_rev w ub
  have rt := am_star_axis w (ro_self w pt)
  obtain ⟨n,un,_⟩ := am_total w (ad_axis w uu) b
  obtain ⟨i,nn⟩ := g.reversible.toProbeSum.total n n
  obtain ⟨d,tt,_⟩ := am_total w rt t
  obtain ⟨_,tu,_⟩ := am_total w rt u
  obtain ⟨_,tb,_⟩ := am_total w rt b
  have cn := ad_right w g ut uu (aq_comm w un (am_star_axis w bu)) tu
  have nm := ad_right w g ut un (rr_square_star w uu ub cm) tb
  have sum := ag_distrib w ut tu tb tt
  have qi := raq_medial w cn (an_swap w nm) cq nn sum
  exact ⟨u,c,n,t,b,d,uu,cz,hs_pair_product w bu un,ub,ut,pt,tt,i,nn,q,pq,an_swap w qi⟩

#print axioms thermal_turn_square
#print axioms thermal_turn_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
