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

/-- The two exchanged rows have outer weights summing to the
    negative unit. Adding the unweighted row therefore leaves just
    three copies of the middle reading. -/
theorem particle_cyclic_sum (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (row : Blend Q e o e e e o i j k o x)
    (left : Blend Q e o m e n o i j k o y)
    (right : Blend Q e o n e m o i j k o z)
    (yz : IntrinsicSum Q y z u) (total : IntrinsicSum Q x u v) :
    am_mul Q e o t j v := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  have pair := particle_blend_add w (particle_blend_swap w ri rj rk (am_null w) left)
    (particle_blend_swap w ri rj rk (am_null w) right) mn two (an_swap w mn) oo yz
  have sum := particle_blend_add w (particle_blend_swap w ri rj rk (am_null w) row)
    pair neg (an_swap w three) neg oo total
  obtain ⟨b,tj,_⟩ := am_total w (an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three) j
  have middle : Blend Q e o i j k o o t o o b :=
    ⟨o,b,o,o,o,b,am_zero_right w ri,aq_comm w tj rj,am_zero_right w rk,am_zero_left,
      oo,(zero b).2,(zero b).1⟩
  exact am_move w tj am_refl am_refl (particle_blend_same w middle sum)

#print axioms particle_cyclic_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
