import ParticleCompositionReturn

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

/-- The displacement from a product reading back to its axis index
    is measured in units of one third of the degree. -/
theorem particle_center_offset (w : rw_marked Q e o f M D₀ P)
    (td : am_mul Q e o t d e) (dn : IntrinsicSum Q d n o)
    (value : ∃ y, am_mul Q e o n j y ∧ IntrinsicSum Q y i z) :
    ∀ u, IntrinsicSum Q z u i ↔ am_mul Q e o t u j := by
  obtain ⟨y,ny,yi⟩ := value
  obtain ⟨v,dv,_⟩ := am_total w (ad_axis w (am_reverse w td)) j
  have tj : am_mul Q e o t v j := by
    obtain ⟨l,tl,_⟩ := am_total w (ad_axis w td) v
    exact am_move w tl am_refl am_refl (am_rev (am_assoc w td dv am_one_left tl))
  have vy := ad_right w (an_group w) dn dv ny am_zero_left
  have vz := an_swap w (az_rotate w vy yi (((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1))
  have nt : ¬ SameRow Q t o := fun a => am_one_live w ((am_zero w td).mpr (.inl a))
  intro u
  constructor
  · intro zu
    exact am_move w tj am_refl ((an_group w).cancel vz zu am_refl) am_refl
  intro tu
  exact (ag_rows w am_refl ((am_cancel w nt tj tu).mpr am_refl) am_refl).mp vz

#print axioms particle_center_offset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
