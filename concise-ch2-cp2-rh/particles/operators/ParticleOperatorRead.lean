import ParticleOperator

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

/-- Compare the image of the compact column at its label with
    the original diagonal. Its reciprocal normalizes all four
    measured coefficients and the image by the same scalar. -/
theorem particle_operator_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (op : SharedOperator Q e o K L 𝓣)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (row : DegreeRow Q e o K x a q s m B C D) :
    (∃ z, OperatorRead Q e o K 𝓣 x z) ∧
    ∀ z, OperatorRead Q e o K 𝓣 x z ↔ Blend Q e o m B C D I J N W z := by
  have col := particle_column Q e o K x
  obtain ⟨H',th⟩ := op.1 _ col
  have wh := (weights _ _).mp th
  obtain ⟨y,hy⟩ := (particle_span w kc two three wh.2.1 x).1
  obtain ⟨u,v,b,c,aa,au,ta,tu,mb,mc,mv,_,_,d,hit,dm⟩ := particle_row_terms w kc lp two three row
  have law := particle_column_law w kc two three row.1 aa au ta tu
  have raw := particle_weighted_read w kc two three wh law hy
  have rm := ad_axis w mb
  obtain ⟨z,my,_⟩ := am_total w rm y
  have scaled := particle_blend_scale w raw (am_one_right w rm) mb mc mv my
  have ru := am_closed w aa row.1.1
  have blend := particle_blend_swap w rm (am_closed w mb (am_closed w ta row.1.1))
    (am_closed w mc (am_closed w tu ru)) (am_closed w mv (am_closed w au ru)) scaled
  have dz := particle_reassociate w dm my am_one_left
  have nd : ¬ SameRow Q d o := fun h => am_one_live w ((am_zero w dm).mpr (.inl h))
  refine ⟨⟨z,H',y,d,th,hy,hit,dz⟩,?_⟩
  intro Z
  constructor
  · rintro ⟨G',Y,E,tg,gy,other,ez⟩
    have hY := (op.2.2.1 _ _ _ tg th x Y).mp gy
    have ed := particle_section_single w kc two three col other hit
    have yy := particle_section_single w kc two three wh.2.1 hY hy
    have zz := (am_cancel w nd dz (am_move w ez ed am_refl yy)).mpr am_refl
    obtain ⟨_,_,_,_,_,_,mi,bj,cn,dw,ik,jl,rs⟩ := blend
    exact ⟨_,_,_,_,_,_,mi,bj,cn,dw,ik,jl,(ag_rows w am_refl am_refl zz).mp rs⟩
  intro test
  exact ⟨H',y,d,th,hy,hit,am_move w dz am_refl (particle_blend_same w blend test) am_refl⟩

#print axioms particle_operator_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
