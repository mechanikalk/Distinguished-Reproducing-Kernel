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

/-- Equal coefficients give three units at the original probe and
    zero at each image. Scaling by the recovered inverse of three
    isolates the original point without changing either zero. -/
theorem particle_cyclic_seed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (td : am_mul Q e o t d e) (rd : Aligned Q e d)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o) :
    ∃ H', PowerSpace Q e o K r H' ∧ PlaneFit Q e o H' (BlockTwo Q e o f) d d d o ∧
      H' x e ∧ H' y o ∧ H' z o := by
  obtain ⟨H',sh,power,fit⟩ := (particle_block_realize w kc two three).2.1 d d d rd rd rd
  have axes : Aligned Q e m ∧ Aligned Q e n := by
    obtain ⟨_,_,_,_,_,_,_,terms,_⟩ := left
    obtain ⟨rm,_,rn,_⟩ := particle_plane_aligned w terms
    exact ⟨rm,rn⟩
  have eo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have center : Blend Q e o e e e o e e e o t :=
    ⟨e,e,e,o,r,e,am_one_left,am_one_left,am_one_left,am_zero_left,two,eo,three⟩
  have side : ∀ {a b}, Aligned Q e a → Aligned Q e b → IntrinsicSum Q a b g →
      Blend Q e o a e b o e e e o o := by
    intro a b ra rb ab
    exact ⟨a,e,b,o,g,e,am_one_right w ra,am_one_left,am_one_right w rb,am_zero_left,
      ab,eo,an_swap w neg⟩
  have de := am_one_right w rd
  have dz := am_zero_right w rd
  exact ⟨H',⟨sh,power⟩,fit,
    particle_coupling_read w kc sh fit row
      (particle_blend_scale w center de de de dz (am_reverse w td)),
    particle_coupling_read w kc sh fit left
      (particle_blend_scale w (side axes.1 axes.2 mn) de de de dz dz),
    particle_coupling_read w kc sh fit right
      (particle_blend_scale w (side axes.2 axes.1 (an_swap w mn)) de de de dz dz)⟩

#print axioms particle_cyclic_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
