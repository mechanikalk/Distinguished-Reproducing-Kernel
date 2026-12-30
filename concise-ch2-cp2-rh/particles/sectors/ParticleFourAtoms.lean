import ParticleAtoms

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}

/-- All four minimal spaces occur. No two have the same
    membership, and every live minimal space is one of them. -/
theorem particle_four_atoms (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    SharedAtom Q e o K L (PowerSpace Q e o K o) ∧
    SharedAtom Q e o K L (PowerSpace Q e o K e) ∧
    SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
    SharedAtom Q e o K L (PowerSpace Q e o K t) ∧
    (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K e F') ∧
    (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K r F') ∧
    (¬ ∀ F', PowerSpace Q e o K o F' ↔ PowerSpace Q e o K t F') ∧
    (¬ ∀ F', PowerSpace Q e o K e F' ↔ PowerSpace Q e o K r F') ∧
    (¬ ∀ F', PowerSpace Q e o K e F' ↔ PowerSpace Q e o K t F') ∧
    (¬ ∀ F', PowerSpace Q e o K r F' ↔ PowerSpace Q e o K t F') ∧
    ∀ 𝒮, SharedAtom Q e o K L 𝒮 →
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K o F') ∨
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K e F') ∨
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K r F') ∨
      (∀ F', 𝒮 F' ↔ PowerSpace Q e o K t F') := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have oe := roc_next w zero
  have er := roc_next w two
  have rt := roc_next w three
  have s₀ : SectionOrder Q e o K o := (particle_spectrum w kc two three).mpr (.inl am_refl)
  have s₁ : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  have s₂ : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have s₃ : SectionOrder Q e o K t := (particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))
  have make : ∀ {j}, SectionOrder Q e o K j → SharedAtom Q e o K L (PowerSpace Q e o K j) :=
    fun {_} order => (particle_atoms w kc lp two three four).mpr ⟨_,order,fun _ => Iff.rfl⟩
  have sep : ∀ {j n}, SectionOrder Q e o K j → ro_less Q e o j n →
      ¬ ∀ F', PowerSpace Q e o K j F' ↔ PowerSpace Q e o K n F' :=
    fun {_ _} order lt eq => ro_strict w lt ((particle_sector_equal w kc two three order).mp eq)
  refine ⟨make s₀,make s₁,make s₂,make s₃,sep s₀ oe,sep s₀ (ro_trans w oe er),
    sep s₀ (ro_trans w oe (ro_trans w er rt)),sep s₁ er,sep s₁ (ro_trans w er rt),sep s₂ rt,?_⟩
  intro 𝒮 atom
  obtain ⟨j,order,same⟩ := (particle_atoms w kc lp two three four).mp atom
  have move : ∀ {n}, SameRow Q j n → ∀ F', 𝒮 F' ↔ PowerSpace Q e o K n F' :=
    fun {_} jn F' => (same F').trans ((particle_sector_equal w kc two three order).mpr jn F')
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · exact .inl (move jo)
  · exact .inr (.inl (move je))
  · exact .inr (.inr (.inl (move jr)))
  exact .inr (.inr (.inr (move jt)))

#print axioms particle_four_atoms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
