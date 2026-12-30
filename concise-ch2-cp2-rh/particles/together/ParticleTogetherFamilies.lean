import ParticleTogetherPoint
import ParticleTogetherBoth
import ParticleTogetherTransport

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

/-- Compare the two component measurements with the possible
    weights of the whole table, including a witness off both lines. -/
theorem particle_together_families (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (hf : PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e)
    (hg : PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e)
    (pa : PowerSpace Q e o K r A') (ax : A' x e) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let probe := measure F' R' S'
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (∀ Φ, Coupling Q e o t K Φ → live Φ → ∀ q, probe Φ q →
      (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) →
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) →
    (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
      (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
      ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
    (∃ s, Turn Q e o s) ∧
    (∀ s, Turn Q e o s → ∃ T', TableAction K T' ∧ TableAction L T' ∧ T' e e ∧ AxisPhase Q e o T' s) ∧
    (∀ Φ, Coupling Q e o t K Φ →
      ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
        ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
      ((∀ x, Φ x x o) → live Φ →
        (∀ x, ¬ SameRow Q x o → ∃ y z, Φ x y z ∧ ¬ SameRow Q z o) ∧
        (∀ T' U' V' W', TableAction K T' →
          (∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)) →
          (∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) →
          SectionMove T' W' F' → ¬ ∃ q, measure W' U' V' Φ q) ∧
        (∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
          (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨ (SameRow Q i r ∧ JointWeight Q e o K L r Φ))) ∧
        (∀ s T', Turn Q e o s → TableAction K T' → TableAction L T' → T' e e → AxisPhase Q e o T' s →
          ((∃ h, JointGain Q e o T' Φ h) ↔ JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
        (¬ ∃ q, probe Φ q) ∧
        Coupling Q e o t K (OuterReading Q e o F' (Φ e)) ∧ live (OuterReading Q e o F' (Φ e)) ∧
        Coupling Q e o t K (OuterReading Q e o G' (Φ f)) ∧ live (OuterReading Q e o G' (Φ f)) ∧
        (∀ q, probe (OuterReading Q e o F' (Φ e)) q ↔ SameRow Q q l) ∧
        (∀ q, probe (OuterReading Q e o G' (Φ f)) q ↔ SameRow Q q p) ∧
        ∀ x y z, Φ x y z ↔ ∃ i j, OuterReading Q e o F' (Φ e) x y i ∧
          OuterReading Q e o G' (Φ f) x y j ∧ IntrinsicSum Q i j z)) ∧
    let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
      AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
      ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
        ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
          ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
    (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
      ¬ JointWeight Q e o K L e Ψ) ∧
    (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
      ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
        R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  intro measure probe live classify outer
  have rows : ∀ Φ, Coupling Q e o t K Φ → live Φ → (∀ x, Φ x x o) →
      (∃ y a, Φ e y a ∧ ¬ SameRow Q a o) ∧ (∃ y b, Φ f y b ∧ ¬ SameRow Q b o) :=
    fun _ => particle_together_rows w kc lp two three four select first second pa ax
  have none : ∀ Θ, Coupling Q e o t K Θ → (∀ x, Θ x x o) → live Θ → ¬ ∃ q, probe Θ q :=
    fun _ c blank active =>
      (particle_together_both w kc lp two three select first second rows c blank classify outer active).1
  refine ⟨fun _ => particle_alternating_lift w kc lp two three select first second neg,
    turn_exists w,fun _ => particle_line_quarter w kc lp,?_,
    particle_alternating_pair w kc lp two three four select first second neg hf hg⟩
  intro Φ c
  have decompose := particle_alternating_iff w kc lp two three select first second neg c
  refine ⟨decompose,?_⟩
  intro blank active
  obtain ⟨Z',pz,law,_⟩ := decompose.mp blank
  exact ⟨particle_together_point w kc lp two three select rows c active blank,
    particle_together_transport w kc lp select c blank none active,
    fun _ => particle_alternating_indices w kc lp two three four pz law active c,
    fun _ _ => particle_alternating_detect w kc lp two three four pz law active,
    particle_together_both w kc lp two three select first second rows c blank classify outer active⟩

#print axioms particle_together_families
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
