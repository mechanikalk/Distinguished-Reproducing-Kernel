import ParticleTurnsGain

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

/-- The turn fixes its own quadratic and negates its companions.
    The comparison is on the three original graphs. -/
theorem particle_turns_signs (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (rd : Aligned Q e d) (nd : ¬ SameRow Q d o)
    (ph : PowerSpace Q e o K r (SectionScale Q e o d H'))
    (pi : PowerSpace Q e o K r (SectionScale Q e o d I'))
    (pj : PowerSpace Q e o K r (SectionScale Q e o d J'))
    (square : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d H') x y →
      AreaOutput Q e o f (SectionScale Q e o d H') y z → IntrinsicSum Q x z o)
    (hi : ∀ x u v p q, AreaOutput Q e o f (SectionScale Q e o d H') x u → AreaOutput Q e o f (SectionScale Q e o d I') x v →
      AreaOutput Q e o f (SectionScale Q e o d I') u p → AreaOutput Q e o f (SectionScale Q e o d H') v q → IntrinsicSum Q p q o)
    (jh : ∀ x u v p q, AreaOutput Q e o f (SectionScale Q e o d J') x u → AreaOutput Q e o f (SectionScale Q e o d H') x v →
      AreaOutput Q e o f (SectionScale Q e o d H') u p → AreaOutput Q e o f (SectionScale Q e o d J') v q → IntrinsicSum Q p q o)
    (acts : TableAction K (AreaOutput Q e o f (SectionScale Q e o d H')) ∧ TableAction L (AreaOutput Q e o f (SectionScale Q e o d H'))) :
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
      TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
      PlaneDet Q e o f (maps d H') e ∧
      (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
      MotionGain Q e o (maps d H') J' g
    axis d H' I' J' := by
  intro maps axis
  have area := particle_turns_area w kc two three neg ph square
  have rg := (an_axis w neg).1
  refine ⟨acts.1,acts.2,particle_turns_det w kc two three ph area,area,?_,?_,?_⟩
  · apply particle_turns_unscale w rd nd am_unit
    apply particle_turns_gain w kc two three am_unit ph ph area
    intro x u v p q xu xv up vq
    have pq := an_unique w (square x v q xv vq) (square x u p xu up)
    exact am_move w am_one_left am_refl am_refl pq
  · apply particle_turns_unscale w rd nd rg
    apply particle_turns_gain w kc two three rg ph pi area
    intro x u v p q xu xv up vq
    exact sign_mul w neg (an_swap w (hi x u v p q xu xv up vq))
  apply particle_turns_unscale w rd nd rg
  apply particle_turns_gain w kc two three rg ph pj area
  intro x u v p q xu xv up vq
  exact sign_mul w neg (jh x v u q p xv xu vq up)

#print axioms particle_turns_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
