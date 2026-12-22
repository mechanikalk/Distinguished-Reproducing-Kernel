import ParticleProductEven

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

theorem particle_product_suffices (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    PowerSpace Q e o K o H' ∨ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H' →
      KeepsPartnerLine Q e o K L H' := by
  intro either R' rev cells
  rcases either with ph|⟨ph,frame⟩
  · obtain ⟨S',ss,partner⟩ := particle_partner_span w kc lp rev sh
    have order : SectionOrder Q e o K o := ⟨H',sh,live,ph.2⟩
    have ps := particle_partner_preserve w kc lp two three rev cells order ph ss partner
    obtain ⟨a,ratio⟩ := particle_product_flat w kc two three ph live ps
    exact ⟨S',a,ss,partner,ratio⟩
  obtain ⟨S',ps,partner,_,test,_⟩ :=
    (particle_product_selection w kc lp two three four ph live).2.2.2.2 R' rev cells
  obtain ⟨a,ratio⟩ := test.mp frame
  exact ⟨S',a,ps.1,partner,ratio⟩

/-- A quarter-turn of any one admissible reversal supplies a
    second test. Passing these two tests forces the full family. -/
theorem particle_product_two (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e) (turn : Turn Q e o i) :
    ∃ Z', ReverseReading K L Z' ∧ (∀ x y, Z' x y → K x y e ∧ L x y e) ∧
      (∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o i z y) ∧
      ∀ H', SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        (KeepsPartnerLine Q e o K L H' ↔
          (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
            PartnerRead Q e o R' H' S' ∧ SectionRatio Q e o H' S' a) ∧
          (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
            PartnerRead Q e o Z' H' S' ∧ SectionRatio Q e o H' S' a)) := by
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w turn)
  have unit : NormAt Q e o i e := ⟨j,ij,(turn_star w turn ij).2⟩
  obtain ⟨Z',other,both,rotate⟩ := particle_reverse_phase w kc lp rev cells unit
  refine ⟨Z',other,both,rotate,?_⟩
  intro H' sh live
  refine ⟨fun keep => ⟨keep R' rev cells,keep Z' other both⟩,?_⟩
  rintro ⟨left,right⟩
  exact particle_product_suffices w kc lp two three four sh live
    (particle_product_double w kc lp two three four sh live turn rev cells other rotate left right)

#print axioms particle_product_suffices
#print axioms particle_product_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
