import ParticlePairGlobal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Changing the reversal changes both directions of exchange by
    the same unit factor. The relative sign is the double reversal
    sign forced by the order. -/
theorem particle_pair_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K j H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (neg : IntrinsicSum Q e g o) (pow : rpow_at Q e o g j l)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (ps : PowerSpace Q e o K j S') (hs : PartnerRead Q e o R' H' S') :
    ∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) →
      ∃ T' U' a b, PowerSpace Q e o K j T' ∧ PowerSpace Q e o K j U' ∧
        PartnerRead Q e o Z' H' T' ∧ PartnerRead Q e o Z' S' U' ∧
        NormAt Q e o a e ∧ am_mul Q e o a l b ∧
        SectionRatio Q e o S' T' a ∧ SectionRatio Q e o H' U' b ∧
        (∀ c, SectionRatio Q e o S' T' c → SameRow Q c a) ∧
        (∀ d, SectionRatio Q e o H' U' d → SameRow Q d b) := by
  intro Z' other both
  have order : SectionOrder Q e o K j := ⟨H',ph.1,live,ph.2⟩
  obtain ⟨V',sv,back⟩ := particle_partner_span w kc lp rev ps.1
  have twice := particle_partner_double w kc lp two three rev cells neg pow ph ps.1 hs sv back
  obtain ⟨T',st,ht⟩ := particle_partner_span w kc lp other ph.1
  obtain ⟨U',su,aux⟩ := particle_partner_span w kc lp other ps.1
  have pt := particle_partner_preserve w kc lp two three other both order ph st ht
  have pu := particle_partner_preserve w kc lp two three other both order ps su aux
  obtain ⟨_,_,_,_,all⟩ := particle_partner_global w kc lp two three other both rev cells
  obtain ⟨a,_,unit,move⟩ := all j order
  obtain ⟨first,unique⟩ := move H' T' S' ph st ps.1 ht hs
  have second := (move S' U' V' ps su sv aux back).1
  obtain ⟨p,star,norm⟩ := unit
  obtain ⟨b,ab,_⟩ := am_total w (am_star_axis w star) l
  have hu : SectionRatio Q e o H' U' b := by
    intro x p q hx ux
    obtain ⟨d,vx⟩ := (particle_span w kc two three sv x).1
    exact am_compose w ab (twice x p d hx vx) (second x d q vx ux)
  refine ⟨T',U',a,b,pt,pu,ht,aux,⟨p,star,norm⟩,ab,first,hu,unique live,?_⟩
  intro d ratio
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨c,ux⟩ := (particle_span w kc two three su x).1
  exact particle_action_cancel w nz (ratio x z c hx ux) (hu x z c hx ux)

#print axioms particle_pair_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
