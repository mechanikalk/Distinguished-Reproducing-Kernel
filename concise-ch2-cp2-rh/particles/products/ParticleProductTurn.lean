import ParticleOrbitReturn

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

/-- Does every simultaneous reversal with the two unit readings
    send the section to a proportional partner? The scalar can vary
    with the reversal. No order or gain is part of the question. -/
def KeepsPartnerLine (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (H' : X → X → Prop) : Prop :=
  ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
    ∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧ PartnerRead Q e o R' H' S' ∧
      SectionRatio Q e o H' S' a

/-- Comparing a reversal with its quarter-turned version recovers a
    scalar response to the whole turn. Both multipliers are measured
    on the same section. -/
theorem particle_product_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L Z')
    (rotate : ∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o i z y)
    (left : (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
      PartnerRead Q e o R' H' S' ∧ SectionRatio Q e o H' S' a))
    (right : (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
      PartnerRead Q e o Z' H' S' ∧ SectionRatio Q e o H' S' a)) :
    ∃ h, SectionGain Q e o H' i h := by
  obtain ⟨S',a,ss,hs,sa⟩ := left
  obtain ⟨T',b,st,ht,tb⟩ := right
  obtain ⟨u,d,tu,nd⟩ := particle_partner_live w kc two three other.1 st ht live
  obtain ⟨c,hu⟩ := (particle_span w kc two three sh u).1
  obtain ⟨g,su⟩ := (particle_span w kc two three ss u).1
  have bd := tb u c d hu tu
  have nb := fun bo => nd ((am_zero w bd).mpr (.inl bo))
  obtain ⟨h,hb⟩ := ap_divide w (ad_axis w bd) (ad_axis w (sa u c g hu su)) nb
  refine ⟨h,?_⟩
  intro x y z ix hx
  obtain ⟨p,q,pq,qx⟩ := particle_partner_onto w kc lp rev cells x
  have py := (rotate p y).mpr ⟨q,pq,am_move w ix am_refl (am_rev qx) am_refl⟩
  obtain ⟨k,hp⟩ := (particle_span w kc two three sh p).1
  obtain ⟨m,sx⟩ := (particle_span w kc two three ss x).1
  obtain ⟨n,ty⟩ := (particle_span w kc two three st y).1
  have km := hs p q k m pq hp (particle_partner_input w kc ss sx (am_rev qx))
  have mn := am_star_congr w km (ht p y k n py hp ty) am_refl
  obtain ⟨l,hy⟩ := (particle_span w kc two three sh y).1
  obtain ⟨v,hz,_⟩ := am_total w (ad_axis w hb) z
  have bv := particle_reassociate w (aq_comm w hb (ad_axis w bd)) hz (sa x z m hx sx)
  exact ⟨v,hz,particle_section_rows w kc sh hy ((am_cancel w nb (tb y l n hy ty) bv).mpr (am_rev mn))⟩

#print axioms KeepsPartnerLine
#print axioms particle_product_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
