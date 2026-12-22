import ParticleBlockComplete
import ParticleSlope
import ParticleLabelSlices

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

/-- On the actual affine line with first coordinate the unit,
    the three blocks use consecutive powers of the second coordinate. -/
theorem particle_block_chart (w : rw_marked Q e o f M D₀ P) :
    (PlaneFit Q e o F' (BlockOne Q e o f) a b o o → SectionChart Q e o f F' a b o o) ∧
    (PlaneFit Q e o F' (BlockTwo Q e o f) a b c o → SectionChart Q e o f F' a b c o) ∧
    (PlaneFit Q e o F' (BlockThree Q e o f) a b c d → SectionChart Q e o f F' a b c d) := by
  have eval : ∀ s, Aligned Q e s → ∃ p q, am_mul Q e o s s p ∧ am_mul Q e o s p q ∧
      PlaneTerms Q e o e s e s p e s p q := by
    intro s rs
    obtain ⟨p,ss,_⟩ := am_total w rs s
    obtain ⟨q,sp,_⟩ := am_total w rs p
    exact ⟨p,q,ss,sp,am_one_left,am_one_left,ss,am_one_left,am_one_right w rs,am_one_left,sp⟩
  refine ⟨?_,?_,?_⟩
  · intro fit s x point
    obtain ⟨_,_,ss,sp,_⟩ := eval s point.2.1
    obtain ⟨z,hit,val⟩ := fit x e s o o ⟨point,am_refl,am_refl⟩
    exact ⟨z,hit,(particle_blend_linear w ss sp (am_null w) (am_null w)).mp val⟩
  · intro fit s x point
    obtain ⟨p,_,ss,sp,terms⟩ := eval s point.2.1
    obtain ⟨z,hit,val⟩ := fit x e s p o ⟨e,s,_,_,_,_,point,terms,am_refl⟩
    exact ⟨z,hit,(particle_blend_quadratic w ss sp (am_null w)).mp val⟩
  intro fit s x point
  obtain ⟨p,q,ss,sp,terms⟩ := eval s point.2.1
  obtain ⟨z,hit,val⟩ := fit x e s p q ⟨e,s,_,_,_,point,terms⟩
  exact ⟨z,hit,(particle_blend_ray w ss sp).mp val⟩

theorem particle_chart_rows (w : rw_marked Q e o f M D₀ P)
    (chart : SectionChart Q e o f F' a b c d)
    (same : SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) :
    SectionChart Q e o f F' A B C D := by
  intro s x point
  obtain ⟨z,hit,read⟩ := chart s x point
  exact ⟨z,hit,particle_ray_rows w read same⟩

theorem particle_constant_chart (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F') (fixed : ∀ x z, F' x z → SameRow Q a z) :
    SectionChart Q e o f F' a o o o := by
  intro s x point
  obtain ⟨z,hit⟩ := (particle_span w kc two three sec x).1
  have rs := point.2.1
  obtain ⟨_,ss,_⟩ := am_total w rs s
  have po := am_zero_right w (am_closed w ss rs)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨z,hit,_,o,o,a,o,o,ss,po,po,(zero a).2,(zero o).1,am_zero_right w rs,
    (rc_add_zero w am_refl).mpr (fixed x z hit)⟩

#print axioms particle_block_chart
#print axioms particle_chart_rows
#print axioms particle_constant_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
