import ParticleTurnsTransport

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

/-- Read the product at an inverse image of the unit. The unit is
    reached by surjectivity, so no nonvanishing test on an arbitrary
    vector or choice of eigenvector is needed. -/
theorem particle_turns_multiply (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R')
    (left : TableAction K (AreaOutput Q e o f H'))
    (right : TableAction K (AreaOutput Q e o f I'))
    (slide : ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z)
    (other : ∀ x y u v, AreaOutput Q e o f I' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f I' u z → am_mul Q e o b v z)
    (pair : ∀ x y z u v s, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y z →
      R' x u → R' z e → AreaOutput Q e o f I' u v → AreaOutput Q e o f H' v s →
      SameRow Q s c) : am_mul Q e o a b c := by
  obtain ⟨z,ze⟩ := ck.onto e
  obtain ⟨y,yz⟩ := left.onto z
  obtain ⟨x,xy⟩ := right.onto y
  obtain ⟨u,xu⟩ := ck.total x
  obtain ⟨p,yp⟩ := ck.total y
  obtain ⟨v,uv⟩ := right.total u
  obtain ⟨q,pq⟩ := left.total p
  obtain ⟨s,vs⟩ := left.total v
  have ae := slide y z p e yz yp ze q pq
  have bp := other x y u p xy xu yp v uv
  have bs := (hs_action_linear w kc lp left).2.2.2 pq vs bp
  have qa := am_congr w ae (am_one_right w (ad_axis w ae)) am_refl am_refl
  exact aq_comm w (am_move w bs am_refl qa (pair x y z u v s xy yz xu ze uv vs)) (ad_axis w ae)

/-- Squaring a turn and transporting the resulting reversal gives
    the unit as the square of its relative gain. -/
theorem particle_turns_square (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R')
    (act : TableAction K (AreaOutput Q e o f H'))
    (square : ∀ x y z, AreaOutput Q e o f H' x y →
      AreaOutput Q e o f H' y z → IntrinsicSum Q x z o)
    (slide : ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z) :
    am_mul Q e o a a e := by
  apply particle_turns_multiply w kc lp ck act act slide slide
  intro x y z u v s xy yz xu ze uv vs
  have ge := (hs_action_linear w kc lp ck).2.2.2 xu ze (sign_mul w neg (square x y z xy yz))
  exact an_unique w (square u v s uv vs) ((an_left w neg).mp ge)

/-- Reproducing the third turn fixes its relative gain as the
    product of the first two. -/
theorem particle_turns_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R')
    (left : TableAction K (AreaOutput Q e o f H'))
    (right : TableAction K (AreaOutput Q e o f I'))
    (slide : ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z)
    (other : ∀ x y u v, AreaOutput Q e o f I' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f I' u z → am_mul Q e o b v z)
    (last : ∀ x y u v, AreaOutput Q e o f J' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f J' u z → am_mul Q e o c v z)
    (prod : ∀ x y z, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y z →
      AreaOutput Q e o f J' x z) :
    am_mul Q e o a b c := by
  apply particle_turns_multiply w kc lp ck left right slide other
  intro x y z u v s xy yz xu ze uv vs
  have ce := last x z u e (prod x y z xy yz) xu ze s (prod u v s uv vs)
  exact am_congr w ce (am_one_right w (ad_axis w ce)) am_refl am_refl

#print axioms particle_turns_multiply
#print axioms particle_turns_square
#print axioms particle_turns_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
