import ParticleMixingReturn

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

/-- The cyclic products give the square on every point, without a
    scale or exchange condition on the starting graph. -/
theorem particle_rotation_signs (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J') :
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let axis := fun (H' I' J' : X → X → Prop) =>
      (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
        wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (AreaOutput Q e o f H') H' e ∧
      MotionGain Q e o (AreaOutput Q e o f H') I' g ∧ MotionGain Q e o (AreaOutput Q e o f H') J' g
    read H' I' J' → read I' J' H' → read J' H' I' → axis H' I' J' := by
  intro read axis h i j
  have hi := particle_closure_symmetry w kc two three ph pi pj h.2
  have jh := particle_closure_symmetry w kc two three pj ph pi j.2
  have square : ∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z →
      IntrinsicSum Q x z o := by
    intro x y z xy yz
    obtain ⟨a,ax⟩ := i.1.onto x
    obtain ⟨b,ab⟩ := h.1.total a
    obtain ⟨c,bc⟩ := j.1.total b
    have cx := particle_area_unique w kc two three pi (j.2 a b c ab bc) ax
    have zc := jh a y b z c (h.2 a x y ax xy) ab yz bc
    exact (ag_rows w cx am_refl am_refl).mp (an_swap w zc)
  have area := particle_turns_area w kc two three neg ph square
  have rg := (an_axis w neg).1
  refine ⟨square,area,?_,?_,?_⟩
  · apply particle_turns_gain w kc two three am_unit ph ph area
    intro x u v p q xu xv up vq
    have pq := an_unique w (square x v q xv vq) (square x u p xu up)
    exact am_move w am_one_left am_refl am_refl pq
  · apply particle_turns_gain w kc two three rg ph pi area
    intro x u v p q xu xv up vq
    exact sign_mul w neg (an_swap w (hi x u v p q xu xv up vq))
  apply particle_turns_gain w kc two three rg ph pj area
  intro x u v p q xu xv up vq
  exact sign_mul w neg (jh x v u q p xv xu vq up)

#print axioms particle_rotation_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
