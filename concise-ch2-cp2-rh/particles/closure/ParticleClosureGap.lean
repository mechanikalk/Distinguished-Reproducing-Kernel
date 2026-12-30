import ParticleAreaReturn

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

/-- Read the phase gap a second time. On opposite inputs its
    conjugate supplies the same product, so the next gap action
    is multiplication by the measured norm on the opposite input. -/
theorem particle_closure_gap (w : rw_marked Q e o f M D₀ P)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (xy : IntrinsicSum Q x y o) (hx : am_mul Q e o h x p)
    (ty : am_mul Q e o t y q) : am_mul Q e o h p q := by
  obtain ⟨c,hc,prod⟩ := norm
  have law := an_group w
  obtain ⟨_,sum⟩ := law.reversible.toProbeSum.total h c
  have line := (particle_factor_six w phases).2.1
  have zero := (residual_line w (ad_axis w phases.2.2) phases.2.1 gap hc sum).mpr line
  have neg := (ag_rows w am_refl am_refl zero).mp sum
  have rc := am_star_axis w (am_star_rev w hc)
  obtain ⟨_,cx,_⟩ := am_total w rc x
  obtain ⟨_,cy,_⟩ := am_total w rc y
  have cp := an_unique w (ag_distrib w xy cx cy (am_zero_right w rc))
    (an_swap w (ad_right w law neg hx cx am_zero_left))
  exact particle_reassociate w prod (am_move w cy am_refl am_refl cp) ty

#print axioms particle_closure_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
