import ParticleDiagonalReturn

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

/-- The two phases can vary independently while the full comparison returns.
    Scale the sections inside the compact span and preserve the two summands of
    the diagonal separately. -/
theorem particle_factor_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pa : NormAt Q e o a e) (pb : NormAt Q e o b e) :
    ∃ A' B', PairResolution Q e o A' B' ∧
      SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b := by
  obtain ⟨sf,sg,diag⟩ := (particle_diagonal_exact w kc lp two three).mp pair
  refine ⟨SectionScale Q e o a F',SectionScale Q e o b G',?_,?_,?_⟩
  · refine (particle_diagonal_exact w kc lp two three).mpr ⟨?_,?_,?_⟩
    · obtain ⟨_,sa,_⟩ := pa
      exact fun S col mul add eq => mul a F' (am_star_axis w sa) (sf S col mul add eq)
    · obtain ⟨_,sb,_⟩ := pb
      exact fun S col mul add eq => mul b G' (am_star_axis w sb) (sg S col mul add eq)
    rintro x y z ⟨u,fu,au⟩ ⟨v,gv,bv⟩
    obtain ⟨n,⟨p,q,up,vq,pq⟩,xx⟩ := diag x u v fu gv
    exact ⟨n,⟨p,q,particle_diagonal_phase w pa up au,particle_diagonal_phase w pb vq bv,pq⟩,xx⟩
  · rintro x y z fy ⟨u,fu,au⟩
    exact am_move w au am_refl (particle_section_single w kc two three sf fu fy) am_refl
  rintro x y z gy ⟨v,gv,bv⟩
  exact am_move w bv am_refl (particle_section_single w kc two three sg gv gy) am_refl

#print axioms particle_factor_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
