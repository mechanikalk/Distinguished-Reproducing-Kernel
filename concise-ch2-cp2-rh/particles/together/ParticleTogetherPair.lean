import ParticleTogetherCompare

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

/-- First determine the two independently tested gains. Membership
    in the resulting two-frame family is equivalent to unit return
    under every simultaneous change, even those changing signed area. -/
theorem particle_together_pair (w : rw_marked Q e o f M D₀ P)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (kt : TableAction K T')
    (c : Coupling Q e o t K Φ) (d : Coupling Q e o t K Ψ) (move : CouplingMove T' Ψ Φ)
    (compare : CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o)
    (common : ∀ q, CoupledTrace Q e o R' S' Φ q → CoupledTrace Q e o R' S' Ψ q → SameRow Q q e)
    (force : ∀ q s, CoupledTrace Q e o R' S' Φ q → CoupledTrace Q e o R' S' Ψ s →
      SameRow Q q e ∧ SameRow Q s e) :
    (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
      SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
    (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
      ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
        CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o) := by
  have pair : ∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
      SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o := by
    intro q s
    constructor
    · rintro ⟨l,r⟩
      obtain ⟨qe,se⟩ := force q s l r
      exact ⟨qe,se,compare.mp ⟨particle_together_row w l qe,particle_together_row w r se⟩⟩
    rintro ⟨qe,se,blank⟩
    obtain ⟨l,r⟩ := compare.mpr blank
    exact ⟨particle_together_row w l (am_rev qe),particle_together_row w r (am_rev se)⟩
  refine ⟨pair,?_⟩
  intro q
  apply particle_together_all w once kt c d move
  constructor
  · rintro ⟨l,r⟩
    have qe := common q l r
    exact ⟨qe,compare.mp ⟨particle_together_row w l qe,particle_together_row w r qe⟩⟩
  rintro ⟨qe,blank⟩
  obtain ⟨l,r⟩ := compare.mpr blank
  exact ⟨particle_together_row w l (am_rev qe),particle_together_row w r (am_rev qe)⟩

/-- Neither test is dispensable. The second witness is the original
    one read after the inverse motion. -/
theorem particle_together_separate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (kt : TableAction K T')
    (c : Coupling Q e o t K Φ)
    (hit : Φ x x e) (one : CoupledTrace Q e o R' S' Φ e)
    (compare : ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → CouplingMove T' Ψ Φ →
      (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o)) :
    (∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Ψ Φ ∧ ¬ CoupledTrace Q e o R' S' Ψ e) ∧
    (∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Φ Ψ ∧ ¬ CoupledTrace Q e o R' S' Ψ e) := by
  have nonzero : ¬ ∀ u, Φ u u o := fun blank =>
    am_one_live w (particle_section_single w kc two three (c.2.1 x) hit (blank x))
  obtain ⟨Ψ,d,move,_⟩ := particle_together_pull w kc lp select kt c
  obtain ⟨Θ,h,back,_⟩ := particle_together_pull w kc lp select (hs_action_reverse kt) c
  have rev : CouplingMove T' Φ Θ := fun x y u v xu yv z => (back u v x y xu yv z).symm
  exact ⟨⟨Ψ,d,move,fun second => nonzero ((compare Φ Ψ c d move).mp ⟨one,second⟩)⟩,
    ⟨Θ,h,rev,fun first => nonzero ((particle_together_move (Q:=Q) (o:=o) kt rev).1.mpr
      ((compare Θ Φ h c rev).mp ⟨first,one⟩))⟩⟩

#print axioms particle_together_pair
#print axioms particle_together_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
