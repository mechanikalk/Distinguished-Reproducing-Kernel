import NativeIncidenceHeightState

/-! The numerical comparison with the finite coordinate models is separate from the incidence and scale arguments. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

open NativeIncidenceDiagram (Relabel plane_iff)
open NativeRelationSelection (orthogonal)

theorem WholeComparison.unit_and_dimension (h : WholeComparison K) :
    (∀ m, Relabel (@orthogonal m) (Links K) → m=2) ∧
    ∃ e f o, ReturnsAt K e f o ∧ (∀ a, AtUnit K a ↔ a=e) ∧
      (∀ a b k, ReturnsAt K a b k → k=o ∧ a=e) ∧
      (∀ c, (∀ x y z, K x y z → ∃ w, Times (Links K) e f c z w ∧ K x y w) ↔ c=e) := by
  obtain ⟨p,r⟩ := h.exact_geometry
  exact ⟨fun m l => (plane_iff m).mp (l.plane.mpr p),r⟩

#print axioms WholeComparison.unit_and_dimension
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
