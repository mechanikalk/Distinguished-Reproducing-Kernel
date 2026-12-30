import ParticleOrbitReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f x : X}

/-- Every nonblank direction contains a unit label. The reciprocal of
    the diagonal is a real square. Either fixed root gives a scaling. -/
theorem particle_product_unit_label (w : rw_marked Q e o f M D₀ P)
    (nx : ¬ SameRow Q x o) : ∃ u a, ap_value Q e o u u e ∧ am_mul Q e o a x u := by
  obtain ⟨d,xx,_⟩ := ap_total w x x
  have square := ro_diag w xx
  have nd : ¬ SameRow Q d o := fun h => nx ((ah_anisotropic w xx).mp h)
  obtain ⟨m,_,_,_,_,md,_⟩ := am_inverse w (am_star_axis w (ro_self w square)) nd
  obtain ⟨a,star,aa⟩ := ro_quot w square (ro_unit w).1 nd md
  obtain ⟨u,ax,_⟩ := am_total w (ad_axis w aa) x
  exact ⟨u,a,aq_norm w xx ax star aa md,ax⟩

#print axioms particle_product_unit_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
