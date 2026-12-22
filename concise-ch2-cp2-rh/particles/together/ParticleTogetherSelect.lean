import ParticleTogetherPair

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Allow the scalar to vary with the frame. The same family
    is recovered even with this weaker comparison. -/
theorem particle_together_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (kt : TableAction K T')
    (c : Coupling Q e o t K Φ)
    (pair : ∀ Ψ, Coupling Q e o t K Ψ → CouplingMove T' Ψ Φ →
      ∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
        SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) :
    (((∃ q, CoupledTrace Q e o R' S' Φ q) ∧
      ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
        ∃ s, CoupledTrace Q e o R' S' Θ s) ↔ ∀ x, Φ x x o) := by
  constructor
  · rintro ⟨⟨q,left⟩,all⟩
    obtain ⟨Ψ,d,move,_⟩ := particle_together_pull w kc lp select kt c
    obtain ⟨s,right⟩ := all _ _ kt d move
    exact ((pair Ψ d move q s).mp ⟨left,right⟩).2.2
  intro blank
  refine ⟨⟨e,(once Φ c).mpr ⟨blank e,blank f⟩⟩,?_⟩
  intro U' Θ ku h pass
  have zero := (particle_together_move (o:=o) (Q:=Q) ku pass).1.mpr blank
  exact ⟨e,(once Θ h).mpr ⟨zero e,zero f⟩⟩

#print axioms particle_together_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
