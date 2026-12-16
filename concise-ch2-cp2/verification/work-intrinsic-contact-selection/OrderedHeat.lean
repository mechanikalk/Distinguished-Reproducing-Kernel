import OrderedHeatPoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw PolarThermal Release Temperature
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

/-- Testing the first axis supplies a square root that is itself
    represented by the norm of an axial label. -/
theorem ordered_heat_roots (r : ReturnsAt K e f o)
    (heat : ∀ x, Radial (Links K) e x → ∃ w, Temperature.Response K e f x 3 2 w) :
    ∀ t, SquareValue (Links K) e f t →
      ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b t := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  apply ordered_heat_unshift p ab
  rintro t a ⟨x,_,adj,m⟩ add
  exact (ordered_heat_point r (line_pair p adj.radial adj m) add).mp (heat x adj.radial)

/-- Conversely the diagonal at every point is a norm, so the
    represented roots supply a response on the entire plane. -/
theorem ordered_heat_all (r : ReturnsAt K e f o)
    (roots : ∀ t, SquareValue (Links K) e f t →
      ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b t) :
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  intro x
  obtain ⟨d,_,cell,_⟩ := rises r x
  exact (ordered_heat_cell r cell).mpr (roots d (Temperature.diagonal r cell).1)

theorem ordered_heat_iff (r : ReturnsAt K e f o) :
    (∀ x, Radial (Links K) e x → ∃ w, Temperature.Response K e f x 3 2 w) ↔
    ∀ t, SquareValue (Links K) e f t →
      ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b t :=
  ⟨ordered_heat_roots r, fun roots x _ => ordered_heat_all r roots x⟩

theorem ordered_heat_axis (r : ReturnsAt K e f o) :
    (∀ x, Radial (Links K) e x → ∃ w, Temperature.Response K e f x 3 2 w) ↔
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w :=
  ⟨fun heat => ordered_heat_all r (ordered_heat_roots r heat), fun heat x _ => heat x⟩

#print axioms ordered_heat_roots
#print axioms ordered_heat_all
#print axioms ordered_heat_iff
#print axioms ordered_heat_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
