import ParticleAreaNeighbor
import ParticleAreaRoot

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

/-- Compare the old selection with a single evaluation of the two
    orders. Every quadratic has a neighbor and unique area outputs
    before any use of perpendicularity or the displacement test. -/
theorem particle_area_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (mn : IntrinsicSum Q m n g)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f)
    (select : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) :
    (∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
      ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
    (∀ H', PowerSpace Q e o K r H' → ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H') ∧
    ∀ H' I', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e → SectionMove T' H' H' →
      PowerSpace Q e o K r I' → SectionMove R' I' H' →
      (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
        AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
        IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
      (CyclicAxis Q e o r t K x y z R' T' H' ↔
        ∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
          AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ∧
      (CyclicAxis Q e o r t K x y z R' T' H' →
        (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
        ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
          AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) := by
  refine ⟨fun _ a ph => particle_area_total w kc two three ph a,?_,?_⟩
  · intro H' ph
    obtain ⟨I',pi,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl ph
    exact ⟨I',pi,fun {_ _} uv h => pull _ _ h uv⟩
  intro H' I' ph unit fixed pi move
  obtain ⟨c,rc,fit⟩ := particle_tripod_form w kc two three mixed ef ph unit fixed
  obtain ⟨count,test,all⟩ := particle_area_neighbor w kc lp two three neg ck dk back xy xz mn first second fr gr aa bb mixed
    ph rc fit unit pi move
  have forced := fun axis => particle_tripod_equation w kc two three neg select H' c axis
    (particle_tripod_ends w kc ph fit).1
  exact ⟨count,⟨fun axis => test.mpr (forced axis),
    fun hit => (select H').mpr ⟨ph,c,fit,(particle_area_root w two neg).mp (test.mp hit)⟩⟩,
    fun axis => all (forced axis)⟩

#print axioms particle_area_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
