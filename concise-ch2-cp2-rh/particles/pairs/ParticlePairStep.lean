import ParticlePairTests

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

/-- Every quarter-turn splits into two equal unit phases. The
    diagonal of the root is a square and cannot be negative one. -/
theorem particle_pair_step (w : rw_marked Q e o f M D₀ P) (turn : Turn Q e o i) :
    ∃ h, NormAt Q e o h e ∧ am_mul Q e o h h i := by
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w turn)
  obtain ⟨h,rh,hh⟩ := rr_root w (turn_axis w turn)
  obtain ⟨b,_,hb,_⟩ := am_star_total w rh
  obtain ⟨n,hn,_⟩ := am_total w rh b
  have bb := rr_square_star w hh hb ij
  have nn := aq_quad w hh bb hn hn (turn_star w turn ij).2
  have ne := (rr_square_split w nn am_one_left).resolve_right
    (fun neg => am_one_live w (ro_proper w (rr_norm w hb hn) (ro_unit w).1 neg).2)
  exact ⟨h,⟨b,hb,am_move w hn am_refl am_refl ne⟩,hh⟩

#print axioms particle_pair_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
