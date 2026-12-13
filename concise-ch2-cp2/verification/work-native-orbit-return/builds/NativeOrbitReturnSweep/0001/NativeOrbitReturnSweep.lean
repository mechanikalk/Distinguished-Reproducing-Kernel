import NativeRayBook

/-! A motion into the unit line up to row agreement suffices on one column.
Saturating the correspondence replaces the image by its radial representative. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction
open NativeIncidencePlane (Same)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X}

theorem orbit_column_sweep (eq : Equivalent Q (Links K))
    (m : ∀ x, Same Q e e x → ∃ y, LabelOrbit K x y ∧ Aligned (Links K) e y) : Sweep Q e := by
  intro x col
  obtain ⟨y,⟨_,tr,xy⟩,u,r,row⟩ := m x col
  exact line_transfer eq.reverse ⟨_,u,saturate_bridge (fun a => links_swap a) (Transport.links tr),
    ⟨y,xy,fun _ => (row _).symm⟩,r⟩

#print axioms orbit_column_sweep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
