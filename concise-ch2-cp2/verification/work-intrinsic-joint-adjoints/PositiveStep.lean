import PositiveBase
import FibreRadius

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

/-- The unit is the label of the constant row. Comparing each
    diagonal with that unit must land on a *second* diagonal. -/
def positive_ladder (K : X → X → X → Prop) (e : X) :=
  ∀ x d, K x x d → ∃ y t u, K y y t ∧ K t t u ∧ K d e u

/-- Landing on a first diagonal needs no temperature or phase. -/
theorem positive_first (r : ReturnsAt K e f o) (xx : K x x d) :
    ∃ y u, K y y u ∧ K d e u := by
  obtain ⟨p,anc,_⟩ := geometry r
  have sd := (Temperature.diagonal r xx).1
  obtain ⟨y,yy,_⟩ := perpendicular_square p anc e sd
  obtain ⟨u,_,k,_⟩ := rises r y
  exact ⟨y,u,k,Range.copy_entry r k yy (p.unit_pair (norm_square_fixed p sd).1)⟩

/-- On two successive diagonals, the intermediate label is forced
    to square to d. The zero/constant tests alone do not assert this. -/
theorem positive_step (r : ReturnsAt K e f o) (xx : K x x d) (yy : K y y t) :
    (∃ u, K t t u ∧ K d e u) ↔ Times (Links K) e f t t d := by
  obtain ⟨p,anc,_⟩ := geometry r
  have sd := (Temperature.diagonal r xx).1
  have ft := Cycle.flip r yy yy
  have de := p.unit_pair (norm_square_fixed p sd).1
  constructor
  · rintro ⟨u,tt,du⟩
    obtain ⟨z,zz,_⟩ := perpendicular_square p anc e sd
    obtain ⟨_,mul⟩ := p.product ft.radial ft.1
    have out := Range.copy_entry r du de zz
    exact ReturnFibre.radius_eq r tt out (line_pair p ft.radial ft mul) zz ▸ mul
  intro mul
  obtain ⟨u,_,tt,_⟩ := rises r t
  exact ⟨u,tt,Range.copy_entry r tt (line_pair p ft.radial ft mul) de⟩

theorem positive_step_unique (r : ReturnsAt K e f o) (xx : K x x d)
    (yy : K y y t) (zz : K z z a) (tu : K t t u) (du : K d e u)
    (av : K a a v) (dv : K d e v) : t=a := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  exact ordered_heat_root_unique p comm (Temperature.diagonal r yy).1 (Temperature.diagonal r zz).1
    ((positive_step r xx yy).mp ⟨_,tu,du⟩) ((positive_step r xx zz).mp ⟨_,av,dv⟩)

#print axioms positive_ladder
#print axioms positive_first
#print axioms positive_step
#print axioms positive_step_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
