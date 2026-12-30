import ParticleSquareDiagonal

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

/-- The existence of any completion forces every reversal to
    supply one. A single common unit reading then detects completion. -/
theorem particle_square_complete (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ PartnerRead Q e o R' F' G' ∧
        (∀ B', SectionSpan Q e o (fun _ => True) K B' → PartnerRead Q e o R' F' B' → Equivalent G' B') ∧
        ((∃ A', PairResolution Q e o F' A') ↔ PairResolution Q e o F' G') ∧
        ∀ x, ap_value Q e o x x e → (PairResolution Q e o F' G' ↔
          (F' o o ∧ ∃ H', SectionSpan Q e o (fun _ => True) K H' ∧ SectionProduct Q e o F' F' H') ∧
          (∃ a b p q, F' x a ∧ G' x b ∧ NormAt Q e o a p ∧ NormAt Q e o b q ∧ IntrinsicSum Q p q e)) := by
  obtain ⟨G',sg,fg⟩ := particle_partner_span w kc lp rev sf
  refine ⟨G',sg,fg,?_,?_,fun _ => particle_square_resolution w kc lp two three rev cells sf sg fg⟩
  · intro B' sb fb
    exact particle_partner_unique w kc lp two three rev cells sf sg sb fg fb
  refine ⟨?_,fun pair => ⟨G',pair⟩⟩
  rintro ⟨A',pair⟩
  have hit := ((particle_partner_resolution w kc lp).mp pair).1
  exact (particle_partner_resolution w kc lp).mpr ⟨hit,sg,R',rev,cells,fg⟩

/-- For each permitted reversal the unit evaluation has a distinct
    partner. The two reproduce every pairing, including all phases. -/
theorem particle_square_example (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e) :
    ∃ F' G', PairResolution Q e o F' G' ∧ PartnerRead Q e o R' F' G' ∧
        F' e e ∧ G' e o ∧ ¬ ∃ a, SectionRatio Q e o F' G' a := by
  obtain ⟨v,ev⟩ := rev.1 e
  have frame := particle_reverse_frame w kc lp rev cells (ap_scalar w am_unit) ev
  let F' := fun x a => ap_value Q e o x e a
  let G' := fun x a => ap_value Q e o x v a
  have first : ∀ x a, F' x a ↔ ap_value Q e o x e a := fun _ _ => Iff.rfl
  have second : ∀ x a, G' x a ↔ ap_value Q e o x v a := fun _ _ => Iff.rfl
  obtain ⟨fe,_,ge,_,_,_,no,_⟩ := particle_primitive_swap w kc lp frame first second
  exact ⟨F',G',particle_frame_resolves w ⟨e,v,frame,first,second⟩,
    (particle_partner_labels w kc lp rev first second).mpr ⟨v,ev,am_refl⟩,fe,ge,no⟩

#print axioms particle_square_complete
#print axioms particle_square_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
