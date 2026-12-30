import ParticleOrbitReturn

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

/-- The product is live even if it vanishes at both labels. In that
    case the two labels are perpendicular, and their sum reads one. -/
theorem particle_product_live (w : rw_marked Q e o f M D₀ P)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (blank : ∀ x, H' x o ↔ F' x o ∨ G' x o) (total : ∀ x, ∃ a, H' x a)
    (rows : ∀ x a, H' x a → SameRow Q a o → H' x o) :
    ∃ x z, H' x z ∧ ¬ SameRow Q z o := by
  have test : ∀ x a b, ap_value Q e o x u a → ap_value Q e o x v b →
      ¬ SameRow Q a o → ¬ SameRow Q b o → ∃ z, H' x z ∧ ¬ SameRow Q z o := by
    intro x a b xu xv na nb
    obtain ⟨z,hz⟩ := total x
    refine ⟨z,hz,?_⟩
    intro zo
    rcases (blank x).mp (rows x z hz zo) with fx|gx
    · exact na (ap_unique w xu ((first x o).mp fx))
    exact nb (ap_unique w xv ((second x o).mp gx))
  obtain ⟨a,ua,_⟩ := ap_total w u v
  rcases ro_cases w a with ao|na
  · have uv := ap_compat w ua am_refl am_refl ao
    have vu := ap_swap w uv am_star_zero
    obtain ⟨x,sum⟩ := (an_group w).reversible.toProbeSum.total u v
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
    exact ⟨x,test x e e (ap_add w uu vu sum zero.2) (ap_add w uv vv sum zero.1)
      (am_one_live w) (am_one_live w)⟩
  exact ⟨u,test u e a uu ua (am_one_live w) na⟩

#print axioms particle_product_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
