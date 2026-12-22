import ParticleClosureReturn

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

/-- The gap is skew under the recovered involution. Its inverse
    cancels precisely the minus sign in the partner reading. -/
theorem particle_turns_partner (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t) (dh : am_mul Q e o d h e)
    (partner : PartnerRead Q e o Z' H' (SectionScale Q e o g H')) :
    PartnerRead Q e o Z' (SectionScale Q e o d H') (SectionScale Q e o d H') := by
  obtain ⟨c,hc,_⟩ := norm
  obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total h c
  have line := (particle_factor_six w phases).2.1
  have zero := (residual_line w (ad_axis w phases.2.2) phases.2.1 gap hc sum).mpr line
  have gh := sign_mul w neg ((ag_rows w am_refl am_refl zero).mp sum)
  obtain ⟨D,_,star,_⟩ := am_star_total w (ad_axis w dh)
  obtain ⟨s,Dc,_⟩ := am_total w (am_star_axis w (am_star_rev w star)) c
  have se := am_star_congr w (ac_star_product w star hc dh Dc) am_star_one am_refl
  have hd := aq_comm w dh (am_star_axis w hc)
  have cd := am_compose w gh hd (am_one_right w (ad_axis w gh))
  have Dg := particle_reassociate w (am_move w Dc am_refl am_refl se) cd am_one_left
  rintro x y p q xy ⟨i,xi,di⟩ ⟨j,yj,dj⟩
  obtain ⟨k,gj,_⟩ := am_total w (ad_axis w gh) j
  exact ac_star_product w star (partner x y i k xy xi ⟨j,yj,gj⟩) di
    (particle_reassociate w Dg gj dj)

#print axioms particle_turns_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
