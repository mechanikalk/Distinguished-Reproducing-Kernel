import ParticleProductReturn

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

/-- Every allowed reversal of H has its partner in the same scalar
    line, represented by a single section A. A may differ from H. -/
def OnePartnerLine (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (H' : X → X → Prop) : Prop :=
  ∃ A', SectionSpan Q e o (fun _ => True) K A' ∧
    ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
      ∃ S', SectionSpan Q e o (fun _ => True) K S' ∧ PartnerRead Q e o R' H' S' ∧
        ∃ a, SectionRatio Q e o A' S' a

/-- Cover the partner readings by at most two output lines. Neither
    representative is required to be the original section. -/
def TwoPartnerLines (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (H' : X → X → Prop) : Prop :=
  ∃ A' B', SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
    ∀ R', ReverseReading K L R' → (∀ x y, R' x y → K x y e ∧ L x y e) →
      ∃ S', SectionSpan Q e o (fun _ => True) K S' ∧ PartnerRead Q e o R' H' S' ∧
        ((∃ a, SectionRatio Q e o A' S' a) ∨ ∃ b, SectionRatio Q e o B' S' b)

theorem particle_pair_cover (h : OnePartnerLine Q e o K L H') :
    TwoPartnerLines Q e o K L H' := by
  obtain ⟨A',sa,all⟩ := h
  refine ⟨A',A',sa,sa,?_⟩
  intro R' rev cells
  obtain ⟨S',ss,hs,a,ratio⟩ := all R' rev cells
  exact ⟨S',ss,hs,.inl ⟨a,ratio⟩⟩

#print axioms OnePartnerLine
#print axioms TwoPartnerLines
#print axioms particle_pair_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
