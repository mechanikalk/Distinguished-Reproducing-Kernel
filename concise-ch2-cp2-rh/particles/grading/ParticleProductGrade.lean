import ParticleGradeValue
import ParticleProductRule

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

/-- The value on a product uses the sum of the two recovered
    orders. The extra unit in the comparison occurs on both sides. -/
theorem particle_product_grade (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (unit : SameRow Q I e) (steps : IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W) :
    ProductRule Q e o K L 𝓣 := by
  intro 𝒮 𝒯 F' G' H' A' B' C' left right mf mg sec mul outA outB outC
  intro x a b c u v z p q m fa gb hc au bv cz ub av pq
  obtain ⟨i,_,first⟩ := (particle_atoms w kc lp two three four).mp left
  obtain ⟨j,_,second⟩ := (particle_atoms w kc lp two three four).mp right
  have ff := (first _).mp mf
  have gg := (second _).mp mg
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨n,ij⟩ := add i j
  have ph := particle_product_power w kc two three ff gg sec mul ij
  have rd := az_diff_axis w ri rj steps.1
  obtain ⟨A,di,_⟩ := am_total w rd i
  obtain ⟨B,dj,_⟩ := am_total w rd j
  obtain ⟨C,dn,_⟩ := am_total w rd n
  obtain ⟨E,ea⟩ := add e A
  obtain ⟨F,eb⟩ := add e B
  obtain ⟨G,ec⟩ := add e C
  have ea' := particle_grade_value w kc lp two three ri rj rn rw unit steps
    ((weights _ _).mp outA) ff.2 fa au di ea
  have fb := particle_grade_value w kc lp two three ri rj rn rw unit steps
    ((weights _ _).mp outB) gg.2 gb bv dj eb
  have gc := particle_grade_value w kc lp two three ri rj rn rw unit steps
    ((weights _ _).mp outC) ph hc cz dn ec
  have ab := mul _ _ _ _ fa gb hc
  have ep := particle_reassociate w ea' ab ub
  have fq := particle_reassociate w fb (aq_comm w ab (particle_section_aligned w kc gg.1 gb))
    (aq_comm w av (particle_section_aligned w kc ((weights _ _).mp outB).2.1 bv))
  obtain ⟨s,ge⟩ := add G e
  have ef := az_rotate w (particle_regroup w ea (ag_distrib w ij di dj dn) ec) (an_swap w eb) ge
  obtain ⟨_,sc,_⟩ := am_total w (an_sum_axis w (ad_axis w gc) am_unit ge) c
  have same := group.single (ad_right w group ef ep fq sc) pq
  exact (ag_rows w am_refl am_refl same).mp (ad_right w group ge gc am_one_left sc)

/-- Classify the full product test before applying any spectral
    constraint. The test fixes the unit and leaves one free step. -/
theorem particle_product_iff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G') :
    (ProductRule Q e o K L 𝓣 ↔ SameRow Q I e ∧ ∃ d, IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W) := by
  constructor
  · intro rule
    have unit := particle_product_unit w kc lp two three four ri rj rn rw weights rule
    exact ⟨unit,particle_product_steps w kc lp two three four third ri rj rn rw unit weights rule⟩
  rintro ⟨unit,d,steps⟩
  exact particle_product_grade w kc lp two three four ri rj rn rw weights unit steps

#print axioms particle_product_grade
#print axioms particle_product_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
