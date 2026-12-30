import ParticleTurnsMultiply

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

theorem particle_turns_scale (w : rw_marked Q e o f M D₀ P)
    (gain : MotionGain Q e o R' H' a) :
    MotionGain Q e o R' (SectionScale Q e o d H') a := by
  rintro x y b c xy ⟨i,xi,di⟩ ⟨j,yj,dj⟩
  exact raq_cross w di (gain x y i j xy xi yj) dj

/-- A motion acting by gains on the three quadratics has only its
    determinant and two signs available. All three readings use
    the same determinant, even when it is not the unit. -/
theorem particle_turns_necessary (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r (SectionScale Q e o d H'))
    (pi : PowerSpace Q e o K r (SectionScale Q e o d I'))
    (pj : PowerSpace Q e o K r (SectionScale Q e o d J'))
    (square : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d H') x y →
      AreaOutput Q e o f (SectionScale Q e o d H') y z → IntrinsicSum Q x z o)
    (squareI : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d I') x y →
      AreaOutput Q e o f (SectionScale Q e o d I') y z → IntrinsicSum Q x z o)
    (product : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d I') x y → AreaOutput Q e o f (SectionScale Q e o d H') y z →
      AreaOutput Q e o f (SectionScale Q e o d J') x z)
    (left : TableAction K (AreaOutput Q e o f (SectionScale Q e o d H')))
    (right : TableAction K (AreaOutput Q e o f (SectionScale Q e o d I')))
    (witness : ∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
      MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) :
    NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
      am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c := by
  obtain ⟨U',ck,_,det,gh,gi,gj⟩ := witness
  obtain ⟨m,_,norm,only,area⟩ := particle_alternating_area w kc lp ck
  obtain ⟨a,ma,sa⟩ := particle_turns_ratio w kc lp two three ck norm area ph (particle_turns_scale w gh)
  obtain ⟨b,mb,sb⟩ := particle_turns_ratio w kc lp two three ck norm area pi (particle_turns_scale w gi)
  obtain ⟨c,mc,sc⟩ := particle_turns_ratio w kc lp two three ck norm area pj (particle_turns_scale w gj)
  have md := am_rev (only D det)
  obtain ⟨u,mu,prod⟩ := norm
  exact ⟨⟨u,am_star_move w mu md am_refl,am_move w prod md am_refl am_refl⟩,a,b,c,
    am_move w ma md am_refl am_refl,am_move w mb md am_refl am_refl,am_move w mc md am_refl am_refl,
    particle_turns_square w kc lp neg ck left square sa,
    particle_turns_square w kc lp neg ck right squareI sb,
    particle_turns_product w kc lp ck left right sa sb sc product⟩

#print axioms particle_turns_scale
#print axioms particle_turns_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
