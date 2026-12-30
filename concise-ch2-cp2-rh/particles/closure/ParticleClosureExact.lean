import ParticleClosureScalar
import ParticleClosureGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Requiring the scaled product to reproduce the third map
    determines the common live scale, even for one cyclic order.
    Test on the image of the unit under the third map so its next
    output is the nonzero scalar three. -/
theorem particle_closure_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (square : ∀ a u s, AreaOutput Q e o f J' a u → AreaOutput Q e o f J' u s → am_mul Q e o t a s)
    (product : ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o) :
    (∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
      AreaOutput Q e o f (SectionScale Q e o d J') x p) ↔ am_mul Q e o d h e := by
  have scale := (particle_power_space w kc lp r).2.1.1
  constructor
  · intro returned
    obtain ⟨x,ex,_⟩ := particle_area_total w kc two three pj e
    obtain ⟨b,xb,_⟩ := particle_area_total w kc two three pj x
    have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
    have bt := am_congr w (square e x b ex xb) (am_one_right w rt) am_refl am_refl
    have rb := am_along rt (am_rev bt)
    have nb : ¬ SameRow Q b o := fun bo =>
      roc_live w (rc_succ (count_one w) two) three (am_trans (am_rev bt) bo)
    obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pi x
    obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
    obtain ⟨v,xv,_⟩ := particle_area_total w kc two three (scale d I' rd pi) x
    obtain ⟨q,vq,_⟩ := particle_area_total w kc two three (scale d H' rd ph) v
    obtain ⟨l,dp,dl⟩ := particle_closure_twice w kc lp two three ph pi rd xu up xv vq
    obtain ⟨_,db,_⟩ := am_total w rd b
    have eq := particle_area_unique w kc two three (scale d J' rd pj)
      (returned x v q xv vq) (particle_closure_scale w xb db)
    have lb := (am_cancel w nd dl db).mpr eq
    obtain ⟨_,dh,_⟩ := am_total w rd h
    have prod := am_compose w dh (product x u p b xu up xb) dp
    have one := (am_cancel w nb (aq_comm w prod rb) (am_one_right w rb)).mpr lb
    exact am_move w dh am_refl am_refl one
  intro dh x v q xv vq
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
  obtain ⟨b,xb,_⟩ := particle_area_total w kc two three pj x
  obtain ⟨_,dp,dl⟩ := particle_closure_twice w kc lp two three ph pi rd xu up xv vq
  have back := particle_reassociate w dh (product x u p b xu up xb) am_one_left
  exact particle_closure_scale w xb (am_move w dl am_refl (am_congr w dp back am_refl am_refl) am_refl)

/-- On the scale recovered by exact composition the square reverses
    each input. No sign is specified in the scale comparison. -/
theorem particle_closure_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (ph : PowerSpace Q e o K r H')
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)
    (dh : am_mul Q e o d h e) :
    ∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o := by
  intro x v q xv vq
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three ph x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
  obtain ⟨l,dp,dl⟩ := particle_closure_twice w kc lp two three ph ph (ad_axis w dh) xu up xv vq
  obtain ⟨b,xb,bx⟩ := (an_group w).inverse x
  obtain ⟨_,hb,_⟩ := am_total w (ad_axis w (am_reverse w dh)) b
  have hp := particle_closure_gap w phases gap norm bx hb (square x u p xu up)
  have same := am_congr w dp (particle_reassociate w dh hp am_one_left) am_refl am_refl
  have qb := am_congr w dl (particle_reassociate w dh hb am_one_left) am_refl same
  exact (ag_rows w am_refl (am_rev qb) am_refl).mp xb

#print axioms particle_closure_exact
#print axioms particle_closure_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
