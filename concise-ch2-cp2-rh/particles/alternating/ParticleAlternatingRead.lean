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

/-- Evaluate the existing product law at the primitive positions and
    at their two shifted positions. All four readings use one calibration. -/
theorem particle_alternating_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (sq : ∀ z, CensusGain Q e o K R' S' A' z ↔ SameRow Q z l)
    (mix : ∀ z, CensusGain Q e o K R' S' B' z ↔ SameRow Q z p) :
    (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) := by
  obtain ⟨example',unique⟩ := particle_composition_select w kc lp two three four rl gap sq mix
  refine ⟨example',?_⟩
  intro Φ rule low high
  have values := (unique Φ rule).mp ⟨low,high⟩
  have dom := particle_line_domain w kc two three four
  have one : Position Q e o K t e :=
    (dom t e).mpr (.inr (.inr (.inr ⟨am_refl,.inr (.inl am_refl)⟩)))
  have pair : Position Q e o K t r :=
    (dom t r).mpr (.inr (.inr (.inr ⟨am_refl,.inr (.inr (.inl am_refl))⟩)))
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have blank := (values t e one o).mpr ((particle_composition_cubic w neg tl rl).mpr oe)
  have unit := (values t r pair e).mpr ((particle_composition_cubic w neg tl rl).mpr two)
  exact ⟨fun z => (low z).trans (sq z),fun z => (high z).trans (mix z),
    fun z => ⟨fun hz => particle_composition_single rule one hz blank,
      fun zo => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev zo) blank⟩,
    fun z => ⟨fun hz => particle_composition_single rule pair hz unit,
      fun ze => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ze) unit⟩⟩

#print axioms particle_alternating_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
