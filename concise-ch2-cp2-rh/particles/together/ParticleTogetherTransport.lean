import ParticleTogetherPull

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

/-- Even moving the reference and the motions cannot give a
    single first-input ratio to a live table with zero diagonal. -/
theorem particle_together_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (c : Coupling Q e o t K Φ) (blank : ∀ x, Φ x x o) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let probe := measure F' R' S'
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (∀ Θ, Coupling Q e o t K Θ → (∀ x, Θ x x o) → live Θ → ¬ ∃ q, probe Θ q) →
    live Φ →
    (∀ T' U' V' W', TableAction K T' →
      (∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)) →
      (∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) →
      SectionMove T' W' F' → ¬ ∃ q, measure W' U' V' Φ q) := by
  intro measure probe live none active T' U' V' W' kt pass back wf
  rintro ⟨q,value⟩
  obtain ⟨Θ,ok,rev,_⟩ := particle_together_pull w kc lp select (hs_action_reverse kt) c
  have good := particle_together_move (Q:=Q) (o:=o) (hs_action_reverse kt) rev
  have step : ∀ x y u v, T' x u → T' y v → ∀ z, Φ x y z ↔ Θ u v z :=
    fun _ _ _ _ xu yv z => (rev _ _ _ _ xu yv z).symm
  exact none Θ ok (good.1.mpr blank) (good.2.mpr active)
    ⟨q,(particle_probe_transport w kc lp kt pass back wf step q).mp value⟩

#print axioms particle_together_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
