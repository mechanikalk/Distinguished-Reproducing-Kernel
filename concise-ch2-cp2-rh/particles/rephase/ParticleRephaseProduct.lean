import ParticleRephaseCarry
import ParticleRephaseCommute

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

/-- The complete test for a quadratic product is preserved on
    pulling back both factors by the same change of phases. -/
theorem particle_rephase_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ku : TableAction K U') (lu : TableAction L U') (cd : am_mul Q e o c d e)
    (fu : MotionGain Q e o U' F' c) (gu : MotionGain Q e o U' G' d)
    (ph : PowerSpace Q e o K r H') (ah : SectionMove U' A' H')
    (closed : ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) :
    ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' A' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f A' u p →
        AreaOutput Q e o f D' x p := by
  obtain ⟨I',pi,ih,test⟩ := closed
  obtain ⟨B',pb,move⟩ := particle_space_pull (particle_power_space w kc lp r) ku lu pi
  have bi : SectionMove U' B' I' := fun {_ _} xy z => move _ _ z xy
  have ba : SectionMove R' B' A' :=
    particle_rephase_neighbor w kc pair first second fr gr fu gu kr ku ph ah bi ih
  have area : ∀ x y u v d, U' x u → U' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fu gu cd
  exact ⟨B',pb,ba,particle_rephase_closed w kc lp ku lu area ah bi test⟩

#print axioms particle_rephase_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
