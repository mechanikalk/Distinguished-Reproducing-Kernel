import ParticleTraceRead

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

/-- The two outer cubics disagree at both frame directions, so even
    after allowing a rescaling they cannot describe the same reading. -/
theorem particle_trace_cubes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D')
    (sw : SectionSpan Q e o (fun _ => True) K W')
    (ff : SectionProduct Q e o F' F' A') (gg : SectionProduct Q e o G' G' C')
    (fa : SectionProduct Q e o F' A' D') (gc : SectionProduct Q e o G' C' W') :
    D' e e ∧ W' e o ∧ (∃ v, D' v o ∧ W' v e) ∧
    (¬ ∃ p, SectionRatio Q e o D' W' p) ∧ (¬ ∃ p, SectionRatio Q e o W' D' p) := by
  obtain ⟨_,v,basis,_,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have ee := (particle_primitive_basis w).2.1
  have vv := basis.2.2.1
  have ev := (particle_product_pair w kc lp ee vv first second).mp pair
  have pf := (particle_primitive_label w kc two three (F':=F')).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three (F':=G')).mpr ⟨v,second⟩
  have fe := (first e e).mpr ee
  have gv := (second v e).mpr vv
  have de := particle_line_unit_product w kc two three sd fa fe
    (particle_line_unit_product w kc two three sa ff fe fe)
  have wv := particle_line_unit_product w kc two three sw gc gv
    (particle_line_unit_product w kc two three sc gg gv gv)
  have we := (particle_orbit_product_zero w kc two three pg.1 sc sw gc e).mpr
    (.inl ((second e o).mpr ev))
  have dv := (particle_orbit_product_zero w kc two three pf.1 sa sd fa v).mpr
    (.inl ((first v o).mpr (ap_swap w ev am_star_zero)))
  refine ⟨de,we,⟨v,dv,wv⟩,?_,?_⟩
  · rintro ⟨p,ratio⟩
    exact am_one_live w ((am_zero w (ratio v o e dv wv)).mpr (.inr am_refl))
  rintro ⟨p,ratio⟩
  exact am_one_live w ((am_zero w (ratio e o e we de)).mpr (.inr am_refl))

#print axioms particle_trace_cubes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
