import ParticleMetricReturn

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

/-- Transport the two complementary actions together. The new
    action preserves the moved reading and still admits its
    displacement as a motion. -/
theorem particle_tripod_carry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (move : SectionMove R' H' I')
    (split : ∃ V', SplitMotion Q K H' V') :
    ∃ W', SplitMotion Q K I' W' := by
  obtain ⟨V',vk,keep,W',wk,back⟩ := split
  have rev := hs_action_reverse ck
  refine ⟨_,action_chain (action_chain rev vk) ck,?_,_,action_chain (action_chain rev wk) ck,?_⟩
  · rintro x y ⟨p,⟨u,xu,up⟩,py⟩ z
    exact (move xu z).symm.trans ((keep up z).trans (move py z))
  rintro x y z ⟨p,⟨u,xu,up⟩,py⟩ ⟨q,⟨v,xv,vq⟩,qz⟩
  have vu := (hs_action_linear w kc lp rev).2.1 xv xu
  have pq := back u p q up (wk.respects ((hs_point_rows w kc lp v u).2.mp vu) am_refl vq)
  exact (hs_action_linear w kc lp ck).2.2.1 py qz xu pq

#print axioms particle_tripod_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
