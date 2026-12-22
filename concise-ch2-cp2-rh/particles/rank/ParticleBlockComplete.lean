import ParticlePure
import ParticleBlocks
import ParticleSynthesis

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

/-- Each of the four scaling tests picks out its own row
    from the expansion of the same section. -/
theorem particle_block_complete (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') :
    (SectionPower Q e o F' o → ∃ i, Aligned Q e i ∧ ∀ x z, F' x z → SameRow Q i z) ∧
    (SectionPower Q e o F' e → ∃ i j, Aligned Q e i ∧ Aligned Q e j ∧
      PlaneFit Q e o F' (BlockOne Q e o f) i j o o) ∧
    (SectionPower Q e o F' r → ∃ i j n, Aligned Q e i ∧ Aligned Q e j ∧ Aligned Q e n ∧
      PlaneFit Q e o F' (BlockTwo Q e o f) i j n o) ∧
    (SectionPower Q e o F' t → ∃ i j n l, Aligned Q e i ∧ Aligned Q e j ∧ Aligned Q e n ∧
      Aligned Q e l ∧ PlaneFit Q e o F' (BlockThree Q e o f) i j n l) := by
  obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩,exp⟩ :=
    particle_plane_span w kc two three sec
  refine ⟨?_,?_,?_,?_⟩
  · intro power
    refine ⟨v₀,r₀,?_⟩
    intro x z hit
    obtain ⟨_,_,point⟩ := particle_frame_at w x
    obtain ⟨_,_,_,_,_,_,_,terms⟩ := particle_plane_terms w point.1 point.2.1
    obtain ⟨_,_,_,_,_,_,law⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    exact (particle_pure_coeff w kc two three sec hit law).1 power
  · intro power
    refine ⟨v₁,v₂,r₁,r₂,?_⟩
    rintro x a b c d ⟨point,co,do'⟩
    obtain ⟨_,_,_,_,_,_,_,terms⟩ := particle_plane_terms w point.1 point.2.1
    obtain ⟨_,_,_,lin,_,_,law⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨z,hit⟩ := (particle_span w kc two three sec x).1
    have same := (particle_pure_coeff w kc two three sec hit law).2.1 power
    exact ⟨z,hit,particle_blend_weights w lin am_refl am_refl (am_rev co) (am_rev do') same⟩
  · intro power
    refine ⟨v₃,v₄,v₅,r₃,r₄,r₅,?_⟩
    rintro x A B C d ⟨_,_,_,_,_,_,point,terms,do'⟩
    obtain ⟨_,_,_,_,quad,_,law⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨z,hit⟩ := (particle_span w kc two three sec x).1
    have same := (particle_pure_coeff w kc two three sec hit law).2.2.1 power
    exact ⟨z,hit,particle_blend_weights w quad am_refl am_refl am_refl (am_rev do') same⟩
  intro power
  refine ⟨v₆,v₇,v₈,v₉,r₆,r₇,r₈,r₉,?_⟩
  rintro x D E F G ⟨_,_,_,_,_,point,terms⟩
  obtain ⟨_,_,_,_,_,cube,law⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
  obtain ⟨z,hit⟩ := (particle_span w kc two three sec x).1
  have same := (particle_pure_coeff w kc two three sec hit law).2.2.2 power
  exact ⟨z,hit,particle_blend_weights w cube am_refl am_refl am_refl am_refl same⟩

#print axioms particle_block_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
