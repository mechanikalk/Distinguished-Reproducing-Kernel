import ParticleTogetherPair
import ParticleTogetherIndependent
import ParticleTogetherGain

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

/-- Intersect the two independent scalar tests with the four
    diagonal comparisons on the same pair of input tables. -/
theorem particle_together_block (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (uv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (mix : ∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
      ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) :
    ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
      CouplingMove (AreaOutput Q e o f H') Ψ Φ →
      (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o) ∧
      ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
        (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
          SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
        (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
          ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
            CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o)) := by
  intro Φ Ψ c d move
  have test := particle_together_compare w kc lp two three select first second once kh mix c d move
  refine ⟨test,?_⟩
  intro active
  apply particle_together_pair w once kh c d move test
  · exact fun _ => particle_together_gain w kc lp two three select first second neg split ks inv ab
      fr gr fs gs ph pi pj ih ji hj kh uv c active d move
  exact fun _ _ => particle_together_independent w kc lp two three select first second neg split ks inv ab
    fr gr fs gs ph pi pj ih ji hj kh uv c active d move

#print axioms particle_together_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
