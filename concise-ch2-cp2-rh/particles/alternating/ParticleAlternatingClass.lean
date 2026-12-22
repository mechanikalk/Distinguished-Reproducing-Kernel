import ParticleAlternatingOrder
import ParticleAlternatingPair
import ParticleAlternatingSwap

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

/-- Test every linear lift, arbitrary table motion, and every accepted
    response. The live and mixed witnesses are constructed together. -/
theorem particle_alternating_class (w : rw_marked Q e o f M D₀ P)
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
    (hg : PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) :
    (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
        (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
        ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∀ R', TableAction K R' → ∃ d, PlaneDet Q e o f R' d ∧ NormAt Q e o d e ∧
        (∀ c, PlaneDet Q e o f R' c → SameRow Q c d) ∧
        ∀ x y u v a b, R' x u → R' y v → wa Q e f o x y a →
          am_mul Q e o d a b → wa Q e f o u v b) ∧
      (∃ s, Turn Q e o s) ∧
      (∀ s, Turn Q e o s → ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧ AxisPhase Q e o R' s) ∧
      (∀ Φ, Coupling Q e o t K Φ →
        ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
          ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
        (∀ s, (∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) ↔
          Aligned Q e s ∧ ∀ x y, Φ x y o) ∧
        (∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
          ∀ h, rpow_at Q e o s t h → JointGain Q e o R' Φ h) ∧
        ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) → ∀ j, SectionOrder Q e o K j →
          ((∀ s R', NormAt Q e o s e → Equivalent R' (am_mul Q e o s) →
            ∀ h, rpow_at Q e o s j h → JointGain Q e o R' Φ h) ↔ SameRow Q j t)) ∧
        ∀ Z', PowerSpace Q e o K e Z' → AreaProduct Q e o f Φ Z' →
          (∀ R' d h k, TableAction K R' → PlaneDet Q e o f R' d →
            Aligned Q e h → am_mul Q e o d h k →
            (MotionGain Q e o R' Z' h ↔ JointGain Q e o R' Φ k)) ∧
          (∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
            (AxisWeight Q e o K L i Z' ↔ JointWeight Q e o K L j Φ)) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) ↔ ∃ y b, Z' y b ∧ ¬ SameRow Q b o) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
            (∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' → R' e e →
              AxisPhase Q e o R' s → ((∃ h, JointGain Q e o R' Φ h) ↔
                JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
            ∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
              (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨
              (SameRow Q i r ∧ JointWeight Q e o K L r Φ)))) ∧
      let live := fun Φ : X → X → X → Prop => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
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
  refine ⟨fun _ => particle_alternating_lift w kc lp two three select first second neg,
    fun _ => particle_alternating_area w kc lp,turn_exists w,
    fun _ => particle_line_quarter w kc lp,?_,
    particle_alternating_pair w kc lp two three four select first second neg hf hg⟩
  intro Φ test
  refine ⟨particle_alternating_iff w kc lp two three select first second neg test,
    fun _ => particle_alternating_swap_iff w kc two three select test,
    particle_alternating_order w kc lp two three select test,
    fun live _ => particle_alternating_order_unique w kc lp two three select test live,?_⟩
  intro Z' pz law
  refine ⟨fun _ _ _ _ => particle_alternating_gain w kc lp two three pz law,
    fun _ _ => particle_alternating_weight w kc lp two three pz law,
    particle_alternating_hit w kc two three pz law,?_⟩
  intro live
  exact ⟨fun _ _ => particle_alternating_detect w kc lp two three four pz law live,
    fun _ => particle_alternating_indices w kc lp two three four pz law live test⟩

#print axioms particle_alternating_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
