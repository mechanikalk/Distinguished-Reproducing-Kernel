import ParticleCompositionUnique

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

/-- Hold the first factor at the unit reading and measure the two
    quadratic outputs. Their agreement with a reading on the varying
    factor selects exactly one product law on the attained positions. -/
theorem particle_composition_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (rn : Aligned Q e n) (gap : IntrinsicSum Q e n p)
    (sq : ∀ z, CensusGain Q e o K R' S' A' z ↔ SameRow Q z n)
    (mix : ∀ z, CensusGain Q e o K R' S' B' z ↔ SameRow Q z p) :
    (∃ Φ, ProductReading Q e o K L Φ ∧
      (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
      (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
    ∀ Φ, ProductReading Q e o K L Φ →
      (((∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
      (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ↔
        ∀ j i, Position Q e o K j i → ∀ z, Φ j i z ↔ ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) := by
  let Ψ := fun j i z => ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z
  have rule : ProductReading Q e o K L Ψ := particle_composition_candidate w rn
  have dom := particle_line_domain w kc two three four
  have left : Position Q e o K e o := (dom e o).mpr (.inr (.inl ⟨am_refl,.inl am_refl⟩))
  have right : Position Q e o K e e := (dom e e).mpr (.inr (.inl ⟨am_refl,.inr am_refl⟩))
  have ne : Ψ e o n := ⟨n,am_one_right w rn,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).2⟩
  have pe : Ψ e e p := ⟨n,am_one_right w rn,an_swap w gap⟩
  have low : ∀ z, Ψ e o z ↔ CensusGain Q e o K R' S' A' z := by
    intro z
    exact ⟨fun hz => (sq z).mpr (particle_composition_single rule left hz ne),
      fun hz => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ((sq z).mp hz)) ne⟩
  have high : ∀ z, Ψ e e z ↔ CensusGain Q e o K R' S' B' z := by
    intro z
    exact ⟨fun hz => (mix z).mpr (particle_composition_single rule right hz pe),
      fun hz => rule.2.1 _ _ _ _ _ _ am_refl am_refl (am_rev ((mix z).mp hz)) pe⟩
  refine ⟨⟨Ψ,rule,low,high⟩,?_⟩
  intro Φ candidate
  constructor
  · rintro ⟨a,b⟩
    exact particle_composition_unique w kc lp two three four candidate rule
      ((a n).mpr ((low n).mp ne)) ((b p).mpr ((high p).mp pe)) ne pe
  intro all
  exact ⟨fun z => (all e o left z).trans (low z),fun z => (all e e right z).trans (high z)⟩

/-- The cancellation comparison for a proposed reading at a cubic
    position uses the same unit for the whole order and its projection. -/
theorem particle_composition_cubic (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (tn : am_mul Q e o t n g)
    (rn : Aligned Q e n) :
    (∃ y, am_mul Q e o n t y ∧ IntrinsicSum Q y i z) ↔ IntrinsicSum Q e z i := by
  have nt := aq_comm w tn rn
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  constructor
  · rintro ⟨y,ny,yi⟩
    have gi := (ag_rows w (am_congr w ny nt am_refl am_refl) am_refl am_refl).mp yi
    exact az_rotate w neg gi (zero i).1
  intro ez
  exact ⟨g,nt,az_rotate w (an_swap w neg) ez (zero z).1⟩

#print axioms particle_composition_select
#print axioms particle_composition_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
