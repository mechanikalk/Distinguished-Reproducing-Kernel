import ThermalPairInputs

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

/-- A scalar and its adjoint sum to a self-adjoint row.
    Its sign can be determined before choosing any rotation. -/
theorem thermal_turn_sign (w : rw_marked Q e o f M D P) (rx : Aligned Q e x) :
    ∃ b t, am_star Q e o x b ∧ IntrinsicSum Q x b t ∧
      (ro_real_square Q e o t ∨ ∃ h, ro_positive Q e o h ∧ IntrinsicSum Q t h o) := by
  obtain ⟨b,_,xb,bx,_⟩ := am_star_total w rx
  obtain ⟨t,xt⟩ := (an_group w).reversible.toProbeSum.total x b
  refine ⟨b,t,xb,xt,?_⟩
  rcases ro_trichotomy w (ap_star_add w xb bx xt (an_swap w xt)) with zero|pos|neg
  · exact .inl (ro_transport w ro_zero (am_rev zero))
  · exact .inl pos.1
  exact .inr neg

/-- Reflect both summands when reversing the sign of their sum. -/
theorem thermal_turn_reverse (w : rw_marked Q e o f M D P)
    (neg : IntrinsicSum Q e n o) (xb : am_star Q e o x b)
    (xt : IntrinsicSum Q x b t) (th : IntrinsicSum Q t h o) :
    ∃ y d, am_mul Q e o n x y ∧ am_star Q e o y d ∧ IntrinsicSum Q y d h := by
  have rn := ad_axis w (sign_unit w neg)
  obtain ⟨y,nx,_⟩ := am_total w rn x
  obtain ⟨d,nb,_⟩ := am_total w rn b
  exact ⟨y,d,nx,am_anti w (an_self w neg) xb nx (aq_comm w nb (am_star_axis w (am_star_rev w xb))),
    ag_distrib w xt nx nb (sign_mul w neg th)⟩

/-- The two sixth roots sum to one. If their products with a
    both have nonnegative trace, so does a. Otherwise negating
    the product with negative trace restores the original cube. -/
theorem thermal_turn_orientation (w : rw_marked Q e o f M D P)
    (cube : hs_cube Q e o a z) :
    ∃ c b t, hs_cube Q e o c z ∧ am_star Q e o c b ∧
      IntrinsicSum Q c b t ∧ ro_real_square Q e o t := by
  have g := an_group w
  have ra : Aligned Q e a := by
    obtain ⟨_,aa,_⟩ := cube
    exact ad_axis w aa
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨n,neg⟩ := g.reversible.onto e o
  obtain ⟨l,zl⟩ := g.reversible.onto z o
  have nn := sign_unit w neg
  have cn : hs_cube Q e o n n := ⟨e,nn,am_one_right w (ad_axis w nn)⟩
  have turn : ∀ {x b t}, hs_cube Q e o x l → am_star Q e o x b → IntrinsicSum Q x b t →
      (∃ h, ro_positive Q e o h ∧ IntrinsicSum Q t h o) →
      ∃ c d h, hs_cube Q e o c z ∧ am_star Q e o c d ∧
        IntrinsicSum Q c d h ∧ ro_real_square Q e o h := by
    rintro x b t cx xb xt ⟨h,ph,th⟩
    obtain ⟨c,d,nx,cd,ch⟩ := thermal_turn_reverse w neg xb xt th
    exact ⟨c,d,h,hs_cube_product w cn cx nx (sign_mul w neg (an_swap w zl)),cd,ch,ph.1⟩
  obtain ⟨x,ux,_⟩ := am_total w (ad_axis w pair.2.2) a
  obtain ⟨y,vy,_⟩ := am_total w pair.1 a
  obtain ⟨b,t,xb,xt,pt⟩ := thermal_turn_sign w (am_closed w ux ra)
  obtain ⟨d,s,yd,ys,ps⟩ := thermal_turn_sign w (am_closed w vy ra)
  rcases pt with pt|nt
  · rcases ps with ps|ns
    · obtain ⟨k,bd⟩ := g.reversible.toProbeSum.total b d
      obtain ⟨j,ts⟩ := g.reversible.toProbeSum.total t s
      have xy := ad_right w g pair.2.1 ux vy am_one_left
      exact ⟨a,k,j,cube,ap_star_add w xb yd xy bd,raq_medial w xt ys xy bd ts,ro_add w pt ps ts⟩
    exact turn (hs_cube_product w (sixth_cube w (sixth_reverse w pair) neg) cube vy
      (sign_mul w neg zl)) yd ys ns
  exact turn (hs_cube_product w (sixth_cube w pair neg) cube ux (sign_mul w neg zl)) xb xt nt

#print axioms thermal_turn_sign
#print axioms thermal_turn_reverse
#print axioms thermal_turn_orientation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
