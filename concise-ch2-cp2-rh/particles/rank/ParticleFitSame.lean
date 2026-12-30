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
variable {K : X → X → X → Prop} {F' G' : X → X → Prop}
variable {e o f a b c d r t x y z A B C D : X}

/-- Every representative of an output row remains an output of
    the section. This holds throughout the compact column span. -/
theorem particle_section_rows (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (fx : F' x y) (yz : SameRow Q y z) : F' x z := by
  refine sec (fun H => H x y → H x z) ?_ ?_ ?_ ?_ fx
  · intro t _ hy
    exact ⟨hy.1,(kc x t z).mpr ((ac_move w am_refl am_refl yz).1 ((kc x t y).mp hy.2))⟩
  · rintro _ _ _ _ ⟨u,hu,au⟩
    exact ⟨u,hu,am_move w au am_refl am_refl yz⟩
  · rintro _ _ _ _ ⟨u,v,hu,hv,uv⟩
    exact ⟨u,v,hu,hv,(ag_rows w am_refl am_refl yz).mp uv⟩
  exact fun _ _ ih eq hy => (eq x z).mp (ih ((eq x y).mpr hy))

/-- Equal coefficient rows identify the entire section graph.
    Only a common tuple at each input is needed. -/
theorem particle_fit_same (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (R : X → X → X → X → X → Prop) (hit : ∀ x, ∃ a b c d, R x a b c d)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (sec' : SectionSpan Q e o (fun _ => True) K G')
    (first : PlaneFit Q e o F' R a b c d) (second : PlaneFit Q e o G' R A B C D)
    (same : SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D) :
    Equivalent F' G' := by
  intro x z
  obtain ⟨i,j,n,l,terms⟩ := hit x
  obtain ⟨u,fu,read⟩ := first x i j n l terms
  obtain ⟨v,gv,read'⟩ := second x i j n l terms
  have uv := particle_blend_same w (particle_blend_move w read same) read'
  exact ⟨fun fz => particle_section_rows w kc sec' gv
      (am_trans (am_rev uv) (particle_section_single w kc two three sec fu fz)),
    fun gz => particle_section_rows w kc sec fu
      (am_trans uv (particle_section_single w kc two three sec' gv gz))⟩

theorem particle_constant_same (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (sec' : SectionSpan Q e o (fun _ => True) K G')
    (first : ∀ x z, F' x z → SameRow Q a z)
    (second : ∀ x z, G' x z → SameRow Q b z) (same : SameRow Q a b) :
    Equivalent F' G' := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨_,three⟩ := add r e
  intro x z
  obtain ⟨u,fu⟩ := (particle_span w kc two three sec x).1
  obtain ⟨v,gv⟩ := (particle_span w kc two three sec' x).1
  exact ⟨fun fz => particle_section_rows w kc sec' gv
      (am_trans (am_rev (second x v gv)) (am_trans (am_rev same) (first x z fz))),
    fun gz => particle_section_rows w kc sec fu
      (am_trans (am_rev (first x u fu)) (am_trans same (second x z gz)))⟩

#print axioms particle_section_rows
#print axioms particle_fit_same
#print axioms particle_constant_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
