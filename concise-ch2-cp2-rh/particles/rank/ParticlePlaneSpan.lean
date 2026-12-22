import ParticlePlaneColumn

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

/-- An expansion belongs to the section itself. A sum or a
    rescaling keeps the same coefficients at every point of the
    frame, including the axes and the origin. -/
theorem particle_plane_span (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F') :
    ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉, PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧
      PlaneExpansion Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ := by
  have add := (an_group w).reversible.toProbeSum.total
  refine sec (fun H => ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉, PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧
    PlaneExpansion Q e o f H v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉) ?_ ?_ ?_ ?_
  · intro y _
    obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,exp⟩ := particle_plane_column w kc two three y
    refine ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,?_⟩
    intro x a b A B C D E F G point terms
    obtain ⟨_,_,_,lin,quad,cube,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    exact ⟨_,_,_,lin,quad,cube,fun s u z sx hit => ray s u z sx hit.2⟩
  · rintro l H' rl ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩,exp⟩
    obtain ⟨_,m₀,_⟩ := am_total w rl v₀
    obtain ⟨_,m₁,_⟩ := am_total w rl v₁
    obtain ⟨_,m₂,_⟩ := am_total w rl v₂
    obtain ⟨_,m₃,_⟩ := am_total w rl v₃
    obtain ⟨_,m₄,_⟩ := am_total w rl v₄
    obtain ⟨_,m₅,_⟩ := am_total w rl v₅
    obtain ⟨_,m₆,_⟩ := am_total w rl v₆
    obtain ⟨_,m₇,_⟩ := am_total w rl v₇
    obtain ⟨_,m₈,_⟩ := am_total w rl v₈
    obtain ⟨_,m₉,_⟩ := am_total w rl v₉
    refine ⟨_,_,_,_,_,_,_,_,_,_,⟨am_closed w m₀ r₀,
      am_closed w m₁ r₁,
      am_closed w m₂ r₂,
      am_closed w m₃ r₃,
      am_closed w m₄ r₄,
      am_closed w m₅ r₅,
      am_closed w m₆ r₆,
      am_closed w m₇ r₇,
      am_closed w m₈ r₈,
      am_closed w m₉ r₉⟩,?_⟩
    intro x a b A B C D E F G point terms
    obtain ⟨Y,Z,W,lin,quad,cube,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨_,ly,_⟩ := am_total w rl Y
    obtain ⟨_,lz,_⟩ := am_total w rl Z
    obtain ⟨_,lw,_⟩ := am_total w rl W
    have lo := am_zero_right w rl
    refine ⟨_,_,_,particle_blend_scale w lin m₁ m₂ lo lo ly,
      particle_blend_scale w quad m₃ m₄ m₅ lo lz,particle_blend_scale w cube m₆ m₇ m₈ m₉ lw,?_⟩
    rintro _ _ _ sx ⟨_,hit,val⟩
    exact particle_ray_scale w (ray _ _ _ sx hit) m₀ ly lz lw val
  · rintro H' I' ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩,exp⟩
      ⟨u₀,u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉,⟨s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈,s₉⟩,exp'⟩
    obtain ⟨_,m₀⟩ := add v₀ u₀
    obtain ⟨_,m₁⟩ := add v₁ u₁
    obtain ⟨_,m₂⟩ := add v₂ u₂
    obtain ⟨_,m₃⟩ := add v₃ u₃
    obtain ⟨_,m₄⟩ := add v₄ u₄
    obtain ⟨_,m₅⟩ := add v₅ u₅
    obtain ⟨_,m₆⟩ := add v₆ u₆
    obtain ⟨_,m₇⟩ := add v₇ u₇
    obtain ⟨_,m₈⟩ := add v₈ u₈
    obtain ⟨_,m₉⟩ := add v₉ u₉
    refine ⟨_,_,_,_,_,_,_,_,_,_,⟨an_sum_axis w r₀ s₀ m₀,
      an_sum_axis w r₁ s₁ m₁,
      an_sum_axis w r₂ s₂ m₂,
      an_sum_axis w r₃ s₃ m₃,
      an_sum_axis w r₄ s₄ m₄,
      an_sum_axis w r₅ s₅ m₅,
      an_sum_axis w r₆ s₆ m₆,
      an_sum_axis w r₇ s₇ m₇,
      an_sum_axis w r₈ s₈ m₈,
      an_sum_axis w r₉ s₉ m₉⟩,?_⟩
    intro x a b A B C D E F G point terms
    obtain ⟨Y,Z,W,lin,quad,cube,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨Y',Z',W',lin',quad',cube',ray'⟩ := exp' _ _ _ _ _ _ _ _ _ _ point terms
    obtain ⟨_,yy⟩ := add Y Y'
    obtain ⟨_,zz⟩ := add Z Z'
    obtain ⟨_,ww⟩ := add W W'
    have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    refine ⟨_,_,_,particle_blend_add w lin lin' m₁ m₂ oo oo yy,
      particle_blend_add w quad quad' m₃ m₄ m₅ oo zz,particle_blend_add w cube cube' m₆ m₇ m₈ m₉ ww,?_⟩
    rintro _ _ _ sx ⟨_,_,hit,hit',val⟩
    exact particle_ray_add w (ray _ _ _ sx hit) (ray' _ _ _ sx hit') m₀ yy zz ww val
  rintro H' I' ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,exp⟩ eq
  refine ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,?_⟩
  intro x a b A B C D E F G point terms
  obtain ⟨_,_,_,lin,quad,cube,ray⟩ := exp _ _ _ _ _ _ _ _ _ _ point terms
  exact ⟨_,_,_,lin,quad,cube,fun s y z sx hit => ray _ _ _ sx ((eq y z).mpr hit)⟩

#print axioms particle_plane_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
