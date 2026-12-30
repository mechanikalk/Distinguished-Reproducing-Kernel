import ParticleProductLabels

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
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The union of the two blank directions is closed under addition
    exactly when the readings lie on one scalar line. -/
theorem particle_product_additive (w : rw_marked Q e o f M D₀ P)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (blank : ∀ x, H' x o ↔ F' x o ∨ G' x o) :
    AdditiveZeros Q o H' ↔ ∃ a, SectionRatio Q e o F' G' a := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro closed
    obtain ⟨i,ui,_⟩ := frame_complete w uu (am_one_live w)
    obtain ⟨j,vj,_⟩ := frame_complete w vv (am_one_live w)
    have iu := ap_swap w ui.2.2.2 am_star_zero
    have jv := ap_swap w vj.2.2.2 am_star_zero
    obtain ⟨z,iz⟩ := (an_group w).reversible.toProbeSum.total i j
    have hz := closed i j z ((blank i).mpr (.inl ((first i o).mpr iu)))
      ((blank j).mpr (.inr ((second j o).mpr jv))) iz
    rcases (blank z).mp hz with fz|gz
    · obtain ⟨a,ju,_⟩ := ap_total w j u
      have ao := ap_unique w (ap_add w iu ju iz (zero a).1) ((first z o).mp fz)
      exact particle_product_phase w uu vv first second vj.2.2.1
        (ap_compat w ju am_refl am_refl ao) jv
    obtain ⟨b,iv,_⟩ := ap_total w i v
    have bo := ap_unique w (ap_add w iv jv iz (zero b).2) ((second z o).mp gz)
    exact particle_product_phase w uu vv first second ui.2.2.1 iu
      (ap_compat w iv am_refl am_refl bo)
  rintro ⟨a,ratio⟩
  have na := particle_product_nonzero w vv first second ratio
  have read : ∀ x, H' x o → ap_value Q e o x u o := by
    intro x hx
    rcases (blank x).mp hx with fx|gx
    · exact (first x o).mp fx
    obtain ⟨b,xu,_⟩ := ap_total w x u
    have bo := ((am_zero w (ratio x b o ((first x b).mpr xu) gx)).mp am_refl).resolve_left na
    exact ap_compat w xu am_refl am_refl bo
  intro x y z hx hy xy
  exact (blank z).mpr (.inl ((first z o).mpr (ap_add w (read x hx) (read y hy) xy (zero o).1)))

#print axioms particle_product_additive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
