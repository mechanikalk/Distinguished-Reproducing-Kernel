import ParticleCyclicSum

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

/-- Multiply each exchanged row by the reciprocal of its first
    weight. All three first weights now agree, while the other
    two columns each sum to zero. -/
theorem particle_cyclic_edges (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (row : Blend Q e o e e e o i j k o x)
    (left : Blend Q e o m e n o i j k o y)
    (right : Blend Q e o n e m o i j k o z)
    (uy : am_mul Q e o n y A) (vz : am_mul Q e o m z B)
    (total : ∃ u, IntrinsicSum Q A B u ∧ IntrinsicSum Q x u v) :
    am_mul Q e o t i v := by
  obtain ⟨u,ab,xu⟩ := total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  have rm := ad_axis w mm
  have rn := ad_axis w nn
  have first := particle_blend_scale w (particle_blend_swap w ri rj rk (am_null w) left)
    (am_reverse w prod) (am_one_right w rn) nn (am_zero_right w rn) uy
  have second := particle_blend_scale w (particle_blend_swap w ri rj rk (am_null w) right)
    prod (am_one_right w rm) mm (am_zero_right w rm) vz
  have pair := particle_blend_add w first second two (an_swap w mn) mn oo ab
  have sum := particle_blend_add w (particle_blend_swap w ri rj rk (am_null w) row)
    pair (an_swap w three) neg neg oo xu
  obtain ⟨b,ti,_⟩ := am_total w (an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three) i
  have edge : Blend Q e o i j k o t o o o b :=
    ⟨b,o,o,o,b,o,aq_comm w ti ri,am_zero_right w rj,am_zero_right w rk,am_zero_left,
      (zero b).2,oo,(zero b).2⟩
  exact am_move w ti am_refl am_refl (particle_blend_same w edge sum)

/-- Reverse the two outer slots and their reciprocal weights together.
    The same recovery now reads the last slot. -/
theorem particle_cyclic_last (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (row : Blend Q e o e e e o i j k o x)
    (left : Blend Q e o m e n o i j k o y)
    (right : Blend Q e o n e m o i j k o z)
    (uy : am_mul Q e o m y A) (vz : am_mul Q e o n z B)
    (total : ∃ u, IntrinsicSum Q A B u ∧ IntrinsicSum Q x u v) :
    am_mul Q e o t k v := by
  have flip : ∀ {a b z}, Blend Q e o a e b o i j k o z → Blend Q e o b e a o k j i o z := by
    rintro a b z ⟨_,_,_,_,_,_,ai,ej,bk,oo,ik,jl,rs⟩
    exact ⟨_,_,_,_,_,_,bk,ej,ai,oo,an_swap w ik,jl,rs⟩
  exact particle_cyclic_edges w two three neg (an_swap w mn) nn mm (am_reverse w prod)
    rk rj ri (flip row) (flip left) (flip right) uy vz total

#print axioms particle_cyclic_edges
#print axioms particle_cyclic_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
