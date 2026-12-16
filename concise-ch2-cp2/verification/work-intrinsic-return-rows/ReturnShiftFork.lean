import ReturnCutRecord


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Move a unit contact to a nonzero row and use the paired slide
    there to exhibit two distinct neighbors. -/
theorem sh_fork (r : ReturnsAt K e f o) (nx : x≠o) :
    ∃ a b, a≠b ∧ Links K x a ∧ Links K x b := by
  have p := r.source.1
  have g := r.source.self_read
  apply p.two_neighbors g
  obtain ⟨a,_,ea⟩ := p.unit_contact g
  obtain ⟨y,⟨_,d,xy⟩,ry⟩ := (p.motions g).1 x
  have br := Transport.links d
  rcases p.2.1 y ry with rfl|⟨_,_,m,ey⟩
  · exact (nx (r.spine.pin ((br.origin xy).mpr r.spine.origin))).elim
  obtain ⟨u,au⟩ := m.2.1.1 a
  obtain ⟨z,zu⟩ := br.right u
  exact ⟨z,(br.edge xy zu).mpr ((m.link ey au).mp ea)⟩

/-- Two common neighbors rule out inequality of the point names. -/
theorem sh_pin (r : ReturnsAt K e f o) (ne : a≠b)
    (xa : Links K x a) (xb : Links K x b) (ya : Links K y a) (yb : Links K y b) :
    ¬ ¬ x=y :=
  fun diff => incidence_rectangle r.spine ⟨x,y,a,b,diff,ne,xa,ya,xb,yb⟩

/-- The incidence rows themselves agree constructively. -/
theorem sh_pin_row (r : ReturnsAt K e f o) (ne : a≠b)
    (xa : Links K x a) (xb : Links K x b) (ya : Links K y a) (yb : Links K y b) :
    SameRow (Links K) x y :=
  SharedMiddle.unseparated_rows r (sh_pin r ne xa xb ya yb)

#print axioms sh_fork
#print axioms sh_pin
#print axioms sh_pin_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
