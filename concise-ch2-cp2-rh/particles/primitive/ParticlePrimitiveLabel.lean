import ParticleContrastReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop} {F' : X → X → Prop}
variable {e o f r t : X}

/-- A first-order section is exactly the pairing with one fixed label.
    The frame coefficients are recovered from the section in one direction
    and from the label in the other. This includes the blank section. -/
theorem particle_primitive_label (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    PowerSpace Q e o K e F' ↔ ∃ y, ∀ x z, F' x z ↔ ap_value Q e o x y z := by
  have agree : ∀ G' u v y, SectionSpan Q e o (fun _ => True) K G' →
      PlaneFit Q e o G' (BlockOne Q e o f) u v o o →
      (∀ x a b i j z, FramePoint Q e o f x a b →
        am_mul Q e o a u i → am_mul Q e o b v j → IntrinsicSum Q i j z → ap_value Q e o x y z) →
      ∀ x z, G' x z ↔ ap_value Q e o x y z := by
    intro G' u v y sec fit pair x z
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨p,gp,read⟩ := fit x a b o o ⟨point,am_refl,am_refl⟩
    obtain ⟨i,au,_⟩ := am_total w point.1 u
    obtain ⟨j,bv,_⟩ := am_total w point.2.1 v
    obtain ⟨s,ij⟩ := (an_group w).reversible.toProbeSum.total i j
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have sum : Blend Q e o a b o o u v o o s :=
      ⟨i,j,o,o,i,j,au,bv,am_zero_left,am_zero_left,(zero i).2,(zero j).2,ij⟩
    have hit := ap_compat w (pair x a b i j s point au bv ij) am_refl am_refl
      (particle_blend_same w sum read)
    exact ⟨fun gz => ap_compat w hit am_refl am_refl (particle_section_single w kc two three sec gp gz),
      fun pz => particle_section_rows w kc sec gp (ap_unique w hit pz)⟩
  constructor
  · rintro ⟨sec,power⟩
    obtain ⟨u,v,ru,rv,fit⟩ := (particle_block_complete w kc two three sec).2.1 power
    obtain ⟨y,pair⟩ := particle_frame_dual w ru rv
    exact ⟨y,agree F' u v y sec fit pair⟩
  rintro ⟨y,label⟩
  obtain ⟨u,v,ru,rv,pair⟩ := particle_frame_pair w y
  obtain ⟨G',sec,power,fit⟩ := (particle_block_realize w kc two three).1 u v ru rv
  have same : Equivalent G' F' := fun x z =>
    (agree G' u v y sec fit pair x z).trans (label x z).symm
  refine ⟨fun S col mul add eq => eq G' F' (sec S col mul add eq) same,?_⟩
  intro s x p z sx fz
  obtain ⟨a,b,sa,az,gb⟩ := power s x p z sx ((same x z).mpr fz)
  exact ⟨a,b,sa,az,(same p b).mp gb⟩

#print axioms particle_primitive_label

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
