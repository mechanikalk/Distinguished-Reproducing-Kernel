import ParticleProductDual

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

/-- For a live quadratic with one blank unit reading, invariance
    of its scalar line under one partner reversal already forces a
    perpendicular blank frame. Conversely such a frame works for
    every allowed reversal. No factorization is supplied. -/
theorem particle_product_reverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (ss : SectionSpan Q e o (fun _ => True) K S') (partner : PartnerRead Q e o R' H' S') :
    (FrameZeros Q e o H' ↔
        (∃ u, ap_value Q e o u u e ∧ H' u o) ∧ ∃ a, SectionRatio Q e o H' S' a) ∧
      (∀ a, SectionRatio Q e o H' S' a → NormAt Q e o a e ∧
        ∀ b, SectionRatio Q e o H' S' b → SameRow Q b a) := by
  have order : SectionOrder Q e o K r := ⟨H',ph.1,live,ph.2⟩
  have ps := particle_partner_preserve w kc lp two three rev cells order ph ss partner
  have norm : ∀ a, SectionRatio Q e o H' S' a → NormAt Q e o a e := by
    intro a scale
    obtain ⟨g,neg,_⟩ := (an_group w).inverse e
    have pow := (particle_partner_sign w kc two three neg order).1.mpr (.inr am_refl)
    obtain ⟨T',st,back⟩ := particle_partner_span w kc lp rev ss
    have twice := particle_partner_double w kc lp two three rev cells neg pow ph ss partner st back
    exact particle_partner_ratio w kc two three rev.1 ph.1 ss st partner back live scale twice
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨u,v,frame,hu,hv⟩
    have swap : PlaneFrame Q e o e v u :=
      ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
    have sv := particle_product_dual w kc lp two three rev cells ps partner frame hu
    have su := particle_product_dual w kc lp two three rev cells ps partner swap hv
    obtain ⟨a,ratio,_⟩ := particle_product_same w kc lp two three four frame ph live hu hv ps su sv
    exact ⟨⟨u,frame.2.1,hu⟩,a,ratio⟩
  · rintro ⟨⟨u,uu,hu⟩,a,ratio⟩
    obtain ⟨v,uv⟩ := rev.1 u
    have frame := particle_reverse_frame w kc lp rev cells uu uv
    have sv := particle_product_dual w kc lp two three rev cells ps partner frame hu
    obtain ⟨_,_,prod⟩ := norm a ratio
    have na := fun ao => am_one_live w ((am_zero w prod).mpr (.inl ao))
    obtain ⟨b,hv⟩ := (particle_span w kc two three ph.1 v).1
    have bo := ((am_zero w (ratio v b o hv sv)).mp am_refl).resolve_left na
    exact ⟨u,v,frame,hu,particle_section_rows w kc ph.1 hv bo⟩
  intro a scale
  refine ⟨norm a scale,?_⟩
  intro b other
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨y,sx⟩ := (particle_span w kc two three ss x).1
  exact particle_action_cancel w nz (other x z y hx sx) (scale x z y hx sx)

#print axioms particle_product_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
