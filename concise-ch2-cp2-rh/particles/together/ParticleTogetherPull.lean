import ParticleTogetherTest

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

/-- Pull both inputs back. Coupling is preserved and every
    representative has the same output graph. -/
theorem particle_together_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (kt : TableAction K T') (test : Coupling Q e o t K Φ) :
    ∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Ψ Φ ∧
      ∀ Θ, CouplingMove T' Θ Φ → ∀ x, Equivalent (Ψ x) (Θ x) := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol _).2.mp kt
  obtain ⟨Ω,paired,step,_⟩ := particle_coupling_pull w kc lp select T' kt lt Φ test
  obtain ⟨left,right⟩ := (select Ω).mp paired
  let Ψ := fun x y z => ∃ u, T' x u ∧ Ω u y z
  have col : ∀ y, PowerSpace Q e o K e (fun x z => Ψ x y z) ∧
      ∀ x u z, T' x u → (Ψ x y z ↔ Ω u y z) := by
    intro y
    have space := particle_power_space w kc lp e
    obtain ⟨H',ph,move⟩ := particle_space_pull space kt lt (left y)
    have same : Equivalent H' (fun x z => Ψ x y z) := by
      intro x z
      constructor
      · intro hz
        obtain ⟨u,xu⟩ := kt.total x
        exact ⟨u,xu,(move x u z xu).mp hz⟩
      rintro ⟨u,xu,uz⟩
      exact (move x u z xu).mpr uz
    exact ⟨space.2.2.1 _ _ ph same,fun x u z xu => (same x z).symm.trans (move x u z xu)⟩
  have pass : CouplingMove T' Ψ Φ := fun x y u v xu yv z =>
    ((col y).2 x u z xu).trans (step u y v z yv)
  refine ⟨Ψ,(select Ψ).mpr ⟨fun y => (col y).1,?_⟩,pass,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := kt.total x
    exact (particle_power_space w kc lp r).2.2.1 _ _ (right u)
      (fun y z => ((col y).2 x u z xu).symm)
  intro Θ move x y z
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  exact (pass x y u v xu yv z).trans (move x y u v xu yv z).symm

theorem particle_together_move (kt : TableAction K T') (move : CouplingMove T' Ψ Φ) :
    ((∀ x, Ψ x x o) ↔ ∀ x, Φ x x o) ∧
    ((∃ x y a, Ψ x y a ∧ ¬ SameRow Q a o) ↔ ∃ x y a, Φ x y a ∧ ¬ SameRow Q a o) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h u
    obtain ⟨x,xu⟩ := kt.onto u
    exact (move x x u u xu xu o).mp (h x)
  · intro h x
    obtain ⟨u,xu⟩ := kt.total x
    exact (move x x u u xu xu o).mpr (h u)
  · rintro ⟨x,y,a,hit,live⟩
    obtain ⟨u,xu⟩ := kt.total x
    obtain ⟨v,yv⟩ := kt.total y
    exact ⟨u,v,a,(move x y u v xu yv a).mp hit,live⟩
  rintro ⟨u,v,a,hit,live⟩
  obtain ⟨x,xu⟩ := kt.onto u
  obtain ⟨y,yv⟩ := kt.onto v
  exact ⟨x,y,a,(move x y u v xu yv a).mpr hit,live⟩

#print axioms particle_together_pull
#print axioms particle_together_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
