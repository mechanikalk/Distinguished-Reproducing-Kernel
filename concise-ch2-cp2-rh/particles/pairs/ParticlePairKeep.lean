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

/-- For a homogeneous input one test for equality of partner lines
    suffices, even though it failed on the entire compact span. -/
theorem particle_pair_keep (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K j H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (ss : SectionSpan Q e o (fun _ => True) K S') (hs : PartnerRead Q e o R' H' S') :
    (∃ a, SectionRatio Q e o H' S' a) ↔ KeepsPartnerLine Q e o K L H' := by
  constructor
  · rintro ⟨p,ratio⟩ Z' other both
    obtain ⟨T',st,ht⟩ := particle_partner_span w kc lp other ph.1
    obtain ⟨_,_,_,_,all⟩ := particle_partner_global w kc lp two three other both rev cells
    obtain ⟨a,_,⟨_,star,_⟩,move⟩ := all j ⟨H',ph.1,live,ph.2⟩
    have second := (move H' T' S' ph st ss ht hs).1
    obtain ⟨b,ap,_⟩ := am_total w (am_star_axis w star) p
    refine ⟨T',b,st,ht,?_⟩
    intro x z y hx tx
    obtain ⟨d,sx⟩ := (particle_span w kc two three ss x).1
    exact am_compose w ap (ratio x z d hx sx) (second x d y sx tx)
  intro keep
  obtain ⟨T',p,st,ht,ratio⟩ := keep R' rev cells
  have same := particle_partner_unique w kc lp two three rev cells ph.1 ss st hs ht
  exact ⟨p,fun x z y hx sx => ratio x z y hx ((same x y).mp sx)⟩

#print axioms particle_pair_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
