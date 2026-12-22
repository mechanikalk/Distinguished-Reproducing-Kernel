import ParticleProductSame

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

/-- If the first label reads zero, its reversed image also reads
    zero on the partner. Homogeneity extends this to every unit label
    perpendicular to the first one, independently of phase. -/
theorem particle_product_dual (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (ps : PowerSpace Q e o K r S') (partner : PartnerRead Q e o R' H' S')
    (frame : PlaneFrame Q e o e u v) (hu : H' u o) : S' v o := by
  obtain ⟨p,up⟩ := rev.1 u
  have other := particle_reverse_frame w kc lp rev cells frame.2.1 up
  obtain ⟨a,_,pv⟩ := frame_phase w other frame
  obtain ⟨b,sp⟩ := (particle_span w kc two three ps.1 p).1
  have bo := (aq_star_zero w (partner u p o b up hu sp)).mpr am_refl
  obtain ⟨_,_,_,scale,sv⟩ := ps.2 a p v b pv sp
  exact particle_section_rows w kc ps.1 sv ((am_zero w scale).mpr (.inr bo))

#print axioms particle_product_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
