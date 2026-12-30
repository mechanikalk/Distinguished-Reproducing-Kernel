import ParticleDirectSum
import ParticleSlotIff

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

variable {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : X}
variable {u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ : X}
variable {y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ : X}

/-- On the unit slice, record first the four ray coefficients
    and then their dependence on the transverse displacement.
    This test of ten proposed entries uses the original section. -/
def SectionReadout (Q : X → X → Prop) (e o f : X) (F' : X → X → Prop)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : X) : Prop :=
  ∀ s x, FramePoint Q e o f x e s → ∃ b c d, RayLaw Q e o F' x v₀ b c d ∧
    RayValue Q e o s v₁ v₂ o o b ∧ RayValue Q e o s v₃ v₄ v₅ o c ∧
    RayValue Q e o s v₆ v₇ v₈ v₉ d

theorem particle_plane_read (w : rw_marked Q e o f M D₀ P)
    (exp : PlaneExpansion Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉) :
    SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ := by
  intro s x point
  have rs := point.2.1
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨q,sp,_⟩ := am_total w rs p
  have terms : PlaneTerms Q e o e s e s p e s p q :=
    ⟨am_one_left,am_one_left,ss,am_one_left,am_one_right w rs,am_one_left,sp⟩
  obtain ⟨_,_,_,lin,quad,cub,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
  exact ⟨_,_,_,ray,(particle_blend_linear w ss sp (am_null w) (am_null w)).mp lin,
    (particle_blend_quadratic w ss sp (am_null w)).mp quad,(particle_blend_ray w ss sp).mp cub⟩

/-- Read the transverse coefficients on the four actual
    components. No scaling assumption is needed on the components. -/
theorem particle_readout_charts (w : rw_marked Q e o f M D₀ P)
    (read : SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉)
    (parts : RayParts Q e o F' A' B' C' D') :
    SectionChart Q e o f A' v₀ o o o ∧ SectionChart Q e o f B' v₁ v₂ o o ∧
    SectionChart Q e o f C' v₃ v₄ v₅ o ∧ SectionChart Q e o f D' v₆ v₇ v₈ v₉ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s x point
    obtain ⟨_,_,_,law,_⟩ := read s x point
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have rs := point.2.1
    obtain ⟨_,ss,_⟩ := am_total w rs s
    have po := am_zero_right w (am_closed w ss rs)
    exact ⟨v₀,(parts _ _ _ _ _ law).1,_,o,o,v₀,o,o,ss,po,po,
      (zero v₀).2,(zero o).1,am_zero_right w rs,(zero v₀).2⟩
  · intro s x point
    obtain ⟨_,_,_,law,lin,_⟩ := read s x point
    exact ⟨_,(parts _ _ _ _ _ law).2.1,lin⟩
  · intro s x point
    obtain ⟨_,_,_,law,_,quad,_⟩ := read s x point
    exact ⟨_,(parts _ _ _ _ _ law).2.2.1,quad⟩
  intro s x point
  obtain ⟨_,_,_,law,_,_,cub⟩ := read s x point
  exact ⟨_,(parts _ _ _ _ _ law).2.2.2,cub⟩

theorem particle_readout_rows (w : rw_marked Q e o f M D₀ P)
    (read : SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉)
    (same : SameRow Q v₀ u₀ ∧ SameRow Q v₁ u₁ ∧ SameRow Q v₂ u₂ ∧ SameRow Q v₃ u₃ ∧ SameRow Q v₄ u₄ ∧
      SameRow Q v₅ u₅ ∧ SameRow Q v₆ u₆ ∧ SameRow Q v₇ u₇ ∧ SameRow Q v₈ u₈ ∧ SameRow Q v₉ u₉) :
    SectionReadout Q e o f F' u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ := by
  obtain ⟨m₀,m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉⟩ := same
  intro s x point
  obtain ⟨b,c,d,law,lin,quad,cub⟩ := read s x point
  exact ⟨b,c,d,fun q y z qx fy => particle_ray_rows w (law q y z qx fy) ⟨m₀,am_refl,am_refl,am_refl⟩,
    particle_ray_rows w lin ⟨m₁,m₂,am_refl,am_refl⟩,particle_ray_rows w quad ⟨m₃,m₄,m₅,am_refl⟩,
    particle_ray_rows w cub ⟨m₆,m₇,m₈,m₉⟩⟩

#print axioms SectionReadout
#print axioms particle_plane_read
#print axioms particle_readout_charts
#print axioms particle_readout_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
