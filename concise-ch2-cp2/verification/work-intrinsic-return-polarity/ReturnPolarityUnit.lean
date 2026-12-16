import ReturnPolaritySphere
import ReturnPolarityOrient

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


/-- The unit sphere is readable without finding the orientation or
    naming the reference. -/
def po_unit_row (Q : X → X → Prop) (x : X) := Q x x ∨ po_other Q x x

theorem po_diag (q : po_datum Q) (x : X) :
    po_unit_row Q x ↔ po_other (po_core Q) x x := by
  have c := (po_admits q).2 x
  rcases po_sides q with ⟨v,w⟩|⟨v,w⟩
  · exact ⟨fun h => (w x x).mpr (h.resolve_left (fun t => c ((v x x).mpr t))),
      fun h => .inr ((w x x).mp h)⟩
  exact ⟨fun h => (w x x).mpr (h.resolve_right (fun t => c ((v x x).mpr t))),
    fun h => .inl ((w x x).mp h)⟩

theorem po_pin_eq {R : X → X → Prop} (v : Equivalent Q R) :
    DistinctAxis Q x ↔ DistinctAxis R x :=
  ⟨fun p {_ _} r row => p ((v.radial _ _).mpr r)
    (fun t => (v _ t).trans ((row t).trans (v _ t).symm)),
   fun p {_ _} r row => p ((v.radial _ _).mp r)
    (fun t => (v _ t).symm.trans ((row t).trans (v _ t)))⟩

theorem po_pin (q : po_datum Q) (x : X) :
    DistinctAxis (po_core Q) x ↔ DistinctAxis Q x := by
  rcases po_sides q with ⟨v,_⟩|⟨v,_⟩
  · exact po_pin_eq v
  obtain ⟨_,_,_,g⟩ := q
  have p := po_opposite g
  exact (po_pin_eq v).trans ((po_pin_eq (po_at g)).trans
    ⟨fun t {_ _} r s => t ((po_ray g p).mpr r) ((po_rows g p).mpr s),
     fun t {_ _} r s => t ((po_ray g p).mp r) ((po_rows g p).mp s)⟩)

/-- Exactly which names can be used as units by an evaluation of
    the recovered compact incidence, with no reference mark supplied. -/
theorem po_units (q : po_datum Q) (x : X) :
    (∃ o M, gr_return (po_core Q) x o M) ↔ DistinctAxis Q x ∧ po_unit_row Q x := by
  obtain ⟨_,_,_,h⟩ := uf_return.mp (po_admits q)
  exact (po_unit h x).trans (and_congr (po_pin q x) (po_diag q x).symm)

theorem po_orbit (q : po_datum Q) :
    (∃ x, po_unit_row Q x ∧ DistinctAxis Q x) ∧
    ∀ x y, po_unit_row Q x → (po_unit_row Q y ↔ ∃ D, Bridge Q Q D ∧ D x y) := by
  obtain ⟨a,b,N,h⟩ := uf_return.mp (po_admits q)
  obtain ⟨p,u⟩ := (po_units q a).mp ⟨b,N,h⟩
  refine ⟨⟨a,u,p⟩,?_⟩
  intro x y r
  constructor
  · intro s
    obtain ⟨D,d,_,xy⟩ := po_transitive h ((po_diag q x).mp r) ((po_diag q y).mp s)
    exact ⟨D,(po_common_group q).mp d,xy⟩
  rintro ⟨D,d,xy⟩
  exact r.imp ((d.edge xy xy).mp) (((po_other_map d).edge xy xy).mp)

#print axioms po_unit_row
#print axioms po_diag
#print axioms po_pin_eq
#print axioms po_pin
#print axioms po_units
#print axioms po_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
