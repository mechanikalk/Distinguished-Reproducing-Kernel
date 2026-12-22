import ParticleCouplingReturn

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

/-- Compare exchange at (y,x) and (y,−x). The original readings
    agree by the quadratic response. The exchanged readings are
    opposites by the linear response. No cancellation of the
    proposed exchange multiplier is needed. -/
theorem particle_alternating_swap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ)
    (swap : ∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) :
    ∀ x y, Φ x y o := by
  obtain ⟨left,right⟩ := (select Φ).mp test
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  have gg := sign_unit w neg
  have one := rpow_one w (ad_axis w gg)
  have square := rpow_succ one two gg
  intro x y
  obtain ⟨a,xa⟩ := (particle_span w kc two three (right x).1 y).1
  obtain ⟨b,yb⟩ := (particle_span w kc two three (right y).1 x).1
  obtain ⟨u,gx,_⟩ := am_total w (ad_axis w gg) x
  obtain ⟨c,ga,uc⟩ := particle_power_gain w (left y).2 one x u a gx xa
  obtain ⟨d,eb,yd⟩ := particle_power_gain w (right y).2 square x u b gx yb
  have bd := am_congr w am_one_left eb am_refl am_refl
  have ac := am_congr w (swap y x b a yb xa) (swap y u d c yd uc) am_refl bd
  exact particle_section_rows w kc (right x).1 xa ((an_fixed w ((an_left w neg).mp ga)).mp ac)

/-- On the zero coupling every scalar works, and having any exchange
    law already puts its multiplier on the scalar axis. -/
theorem particle_alternating_swap_iff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (test : Coupling Q e o t K Φ) :
    (∀ x y a b, Φ x y a → Φ y x b → am_mul Q e o s a b) ↔
      Aligned Q e s ∧ ∀ x y, Φ x y o := by
  constructor
  · intro swap
    have zero := particle_alternating_swap w kc two three select test swap
    exact ⟨ad_axis w (swap o o o o (zero o o) (zero o o)),zero⟩
  rintro ⟨axis,zero⟩ x y a b xa yb
  exact am_move w (am_zero_right w axis) am_refl
    (particle_section_single w kc two three (test.2.1 x) (zero x y) xa)
    (particle_section_single w kc two three (test.2.1 y) (zero y x) yb)

#print axioms particle_alternating_swap
#print axioms particle_alternating_swap_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
