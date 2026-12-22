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

/-- Remove the common representative of two outputs. Liveness
    prevents the first multiplier from vanishing. -/
theorem particle_pair_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sa : SectionSpan Q e o (fun _ => True) K A') (st : SectionSpan Q e o (fun _ => True) K T')
    (live : ∃ x z, S' x z ∧ ¬ SameRow Q z o)
    (left : ∃ a, SectionRatio Q e o A' S' a) (right : ∃ b, SectionRatio Q e o A' T' b) :
    ∃ c, SectionRatio Q e o S' T' c := by
  obtain ⟨a,as'⟩ := left
  obtain ⟨b,at'⟩ := right
  obtain ⟨u,z,su,nz⟩ := live
  obtain ⟨i,au⟩ := (particle_span w kc two three sa u).1
  obtain ⟨j,tu⟩ := (particle_span w kc two three st u).1
  have az := as' u i z au su
  have na := fun ao => nz ((am_zero w az).mpr (.inl ao))
  obtain ⟨c,ca⟩ := ap_divide w (ad_axis w az) (ad_axis w (at' u i j au tu)) na
  refine ⟨c,?_⟩
  intro x p q sx tx
  obtain ⟨m,ax⟩ := (particle_span w kc two three sa x).1
  exact particle_reassociate w ca (as' x m p ax sx) (at' x m q ax tx)

#print axioms particle_pair_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
