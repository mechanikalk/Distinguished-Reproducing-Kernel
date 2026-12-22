import ParticleAlternatingReturn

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Moving only the second argument carries the full outer table.
    The primitive factor stays the same throughout. -/
theorem particle_cyclic_outer (move : SectionMove R' H' I') :
    ∀ u v, R' u v → ∀ x, ∀ z, OuterReading Q e o F' H' x u z ↔
      OuterReading Q e o F' I' x v z := by
  intro u v uv x z
  constructor
  · rintro ⟨a,b,fa,hb,ab⟩
    exact ⟨a,b,fa,(move uv b).mp hb,ab⟩
  rintro ⟨a,b,fa,ib,ab⟩
  exact ⟨a,b,fa,(move uv b).mpr ib,ab⟩

/-- At a fixed primitive weight the same three probes distinguish
    the entire two-input table. Each proposed triple occurs. -/
theorem particle_cyclic_first (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (iso : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
        ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')
    (oi : SectionOrder Q e o K i)
    (hf : PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L i F' ∧ F' x e) :
    let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
      ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
    (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
        ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
    (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
      Equivalent (OuterReading Q e o F' H' x) H') ∧
    (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u)) := by
  intro reads
  obtain ⟨make,extract⟩ := particle_coupling_weight w kc lp two three four select i F' x hf.1 hf.2.2 oi hf.2.1
  have outer : ∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
      Equivalent (OuterReading Q e o F' H' x) H' := by
    intro H' ph
    obtain ⟨test,weight,same⟩ := make H' ph
    exact ⟨⟨test,weight⟩,same⟩
  have lift : ∀ H' I', Equivalent H' I' → ∀ u, Equivalent (OuterReading Q e o F' H' u)
      (OuterReading Q e o F' I' u) := by
    intro H' I' hi u v t
    constructor
    · rintro ⟨a,b,fa,hb,ab⟩
      exact ⟨a,b,fa,(hi v b).mp hb,ab⟩
    rintro ⟨a,b,fa,ib,ab⟩
    exact ⟨a,b,fa,(hi v b).mpr ib,ab⟩
  have recover : ∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u) := by
    rintro Φ ⟨test,weight⟩
    obtain ⟨H',ph,eq,_⟩ := (extract Φ test).mp weight
    have same := (outer H' ph).2
    have rev : Equivalent H' (Φ x) := fun y v => ((eq x y v).trans (same y v)).symm
    exact fun u y v => (eq u y v).trans (lift H' (Φ x) rev u y v)
  refine ⟨?_,outer,recover⟩
  intro a b c ra rb rc
  obtain ⟨H',ph,ha,hb,hc,unique⟩ := iso a b c ra rb rc
  obtain ⟨test,eq⟩ := outer H' ph
  refine ⟨_,test,(eq x a).mpr ha,(eq y b).mpr hb,(eq z c).mpr hc,?_⟩
  intro Ψ trial ja jb jc u v q
  have same := unique (Ψ x) (((select Ψ).mp trial.1).2 x) ja jb jc
  exact (lift H' (Ψ x) same u v q).trans (recover Ψ trial u v q).symm

#print axioms particle_cyclic_outer
#print axioms particle_cyclic_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
