import ParticleCompositionPositions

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

/-- A reading is single-valued on attained positions and respects
    row agreement. Ask whether it adds on actual products in the span.
    Neither a primitive value nor a formula for a reading is specified. -/
def ProductReading (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (Φ : X → X → X → Prop) : Prop :=
  (∀ j i, Position Q e o K j i → ∃ a, Φ j i a ∧ ∀ b, Φ j i b → SameRow Q b a) ∧
  (∀ j i a k l b, SameRow Q j k → SameRow Q i l → SameRow Q a b → Φ j i a → Φ k l b) ∧
  ∀ F' G' H' i j m n u v a b c,
    PowerSpace Q e o K i F' → AxisWeight Q e o K L m F' →
    PowerSpace Q e o K j G' → AxisWeight Q e o K L n G' →
    SectionSpan Q e o (fun _ => True) K H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
    SectionProduct Q e o F' G' H' → IntrinsicSum Q i j u → IntrinsicSum Q m n v →
    Φ i m a → Φ j n b → IntrinsicSum Q a b c → Φ u v c

/-- The same product test on all three quadratic readings fails
    even for unobserved primitive values. The two squares alone force
    the mixed value to be the same as either square. -/
theorem particle_composition_obstruction (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (diff : ¬ SameRow Q p n) :
    ¬ ∃ a b, IntrinsicSum Q a a n ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b n := by
  rintro ⟨a,b,aa,ab,bb⟩
  have ba := (am_cancel w (ri_two_live w two) ((ri_double w two).mpr bb)
    ((ri_double w two).mpr aa)).mpr am_refl
  exact diff ((an_group w).single ((ag_rows w am_refl ba am_refl).mp ab) aa)

/-- A candidate constructed using a free starting step. Its coefficient
    on the transverse index is the already measured unit gap. -/
theorem particle_composition_candidate (w : rw_marked Q e o f M D₀ P) (rn : Aligned Q e n) :
    ProductReading Q e o K L (fun j i a => ∃ z, am_mul Q e o n j z ∧ IntrinsicSum Q z i a) := by
  have law := an_group w
  refine ⟨?_,?_,?_⟩
  · intro j i _
    obtain ⟨z,nj,_⟩ := am_total w rn j
    obtain ⟨a,zi⟩ := law.reversible.toProbeSum.total z i
    refine ⟨a,⟨z,nj,zi⟩,?_⟩
    rintro b ⟨y,ny,yi⟩
    exact law.single ((ag_rows w (am_congr w ny nj am_refl am_refl) am_refl am_refl).mp yi) zi
  · rintro j i a k l b jk il ab ⟨z,nj,zi⟩
    exact ⟨z,am_move w nj am_refl jk am_refl,(ag_rows w am_refl il ab).mp zi⟩
  rintro _ _ _ i j m l u v a b c _ _ _ _ _ _ _ ij ml ⟨x,nx,xm⟩ ⟨y,ny,yl⟩ ab
  obtain ⟨z,nz,_⟩ := am_total w rn u
  exact ⟨z,nz,raq_medial w xm yl (ag_distrib w ij nx ny nz) ml ab⟩

theorem particle_composition_single (Φok : ProductReading Q e o K L Φ)
    (pos : Position Q e o K j i) (ha : Φ j i a) (hb : Φ j i b) : SameRow Q a b := by
  obtain ⟨z,_,only⟩ := Φok.1 j i pos
  exact am_trans (only a ha) (am_rev (only b hb))

#print axioms ProductReading
#print axioms particle_composition_obstruction
#print axioms particle_composition_candidate
#print axioms particle_composition_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
