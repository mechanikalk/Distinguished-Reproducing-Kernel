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

/-- The next forward image and the inverse image are opposite points.
    A quadratic section has the same readings at those points. -/
theorem particle_cyclic_step (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z) (ph : PowerSpace Q e o K r H') :
    ∀ u, R' y u → ∀ b, H' u b ↔ H' z b := by
  intro u yu
  have inv := particle_factor_inverse w kc lp ck dk back
  have cyc : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => an_swap w (back y z x yz ((inv x y).mp xy))
  have zu := particle_factor_three w cyc ((inv z x).mpr xz) xy yu
  have gg := sign_unit w neg
  have even := particle_power_gain w ph.2 (rpow_succ (rpow_one w (ad_axis w gg)) two gg)
  have carry : ∀ b, H' z b → H' u b := by
    intro b hb
    obtain ⟨c,bc,hc⟩ := even z u b ((an_left w neg).mpr zu) hb
    exact particle_section_rows w kc ph.1 hc (am_congr w bc am_one_left am_refl am_refl)
  intro b
  refine ⟨?_,carry b⟩
  intro hb
  obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 z).1
  exact particle_section_rows w kc ph.1 ha
    (particle_section_single w kc two three ph.1 (carry a ha) hb)

/-- Pullback by the forward motion rotates the three quadratic readings.
    Only the original section needs a power law. -/
theorem particle_cyclic_rotation (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z) (ph : PowerSpace Q e o K r H')
    (pull : ∀ x y z, R' x y → (I' x z ↔ H' y z)) :
    (∀ b, I' x b ↔ H' y b) ∧ (∀ b, I' y b ↔ H' z b) ∧ (∀ b, I' z b ↔ H' x b) := by
  obtain ⟨u,yu⟩ := ck.total y
  have step := particle_cyclic_step w kc lp two three neg ck dk back xy xz ph u yu
  have zx := (particle_factor_inverse w kc lp ck dk back z x).mpr xz
  exact ⟨fun b => pull x y b xy,fun b => (pull y u b yu).trans (step b),fun b => pull z x b zx⟩

#print axioms particle_cyclic_step
#print axioms particle_cyclic_rotation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
