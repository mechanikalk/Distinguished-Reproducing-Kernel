import ReturnPolarityCore
import ReturnPolarityMove
import ReturnPolarityPairing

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


/-- Decide which member has loops from the base, with no global
    decision procedure for incidence. -/
theorem po_sides (q : po_datum Q) :
    (Equivalent (po_core Q) Q ∧ Equivalent (po_other (po_core Q)) (po_other Q)) ∨
    (Equivalent (po_core Q) (po_other Q) ∧ Equivalent (po_other (po_core Q)) Q) := by
  obtain ⟨e,o,M,g⟩ := q
  rcases (po_exact g).2.2.1 with h|h
  · exact .inl ⟨po_clean h,po_other_eq (po_clean h)⟩
  have r := po_dirty g ((po_exact g).2.1.mp h)
  have t : Equivalent (po_core Q) (po_other Q) :=
    fun x y => (r x y).trans (po_at g x y).symm
  exact .inr ⟨t,fun x y => (po_other_eq t x y).trans (po_reverse ⟨e,o,M,g⟩ x y)⟩

theorem po_pick (g : gr_base Q e o M) :
    ∃ a N, Radial Q e a ∧ gr_return (po_core Q) a o N := by
  rcases po_choose g with ⟨a,N,ra,h,_⟩|⟨a,N,ra,h,aa⟩
  · exact ⟨a,N,ra,po_move_return h (po_clean (uf_return.mpr ⟨_,_,_,h⟩)).reverse⟩
  exact ⟨a,N,ra,po_move_return h (po_dirty g ⟨a,aa⟩).reverse⟩

theorem po_admits (q : po_datum Q) : uf_datum (po_core Q) := by
  obtain ⟨_,_,_,g⟩ := q
  obtain ⟨_,_,_,h⟩ := po_pick g
  exact uf_return.mpr ⟨_,_,_,h⟩

theorem po_fixed (q : po_datum Q) : Equivalent (po_core (po_core Q)) (po_core Q) :=
  po_clean (po_admits q)

theorem po_closed (q : po_datum Q) : po_datum (po_other Q) := by
  obtain ⟨_,_,_,g⟩ := q
  exact ⟨_,_,_,po_move (po_base g) (po_at g).reverse⟩

theorem po_core_dual (q : po_datum Q) (a : X) (sign : Bool) :
    Agree (Dual (po_core Q) a sign) (Dual Q a sign) := by
  rcases po_sides q with ⟨v,_⟩|⟨v,_⟩
  · exact v.dual a sign
  obtain ⟨_,_,_,g⟩ := q
  exact fun x y z => (v.dual a sign x y z).trans
    (((po_at g).dual a sign x y z).trans (po_dual g sign x y z))

/-- The two orientations have precisely the same whole incidence
    symmetries. They can still be distinguished by a loop. -/
theorem po_group (q : po_datum Q) :
    Bridge (po_other Q) (po_other Q) D ↔ Bridge Q Q D := by
  refine ⟨?_,po_other_map⟩
  intro b
  have d := po_other_map b
  have r := po_reverse q
  exact ⟨b.left,b.right,fun h k => (r _ _).symm.trans ((d.edge h k).trans (r _ _))⟩

theorem po_common_group (q : po_datum Q) :
    Bridge (po_core Q) (po_core Q) D ↔ Bridge Q Q D := by
  refine ⟨?_,po_core_map⟩
  intro b
  rcases po_sides q with ⟨v,_⟩|⟨v,_⟩
  · exact po_move_bridge v b
  exact (po_group q).mp (po_move_bridge v b)

#print axioms po_sides
#print axioms po_pick
#print axioms po_admits
#print axioms po_fixed
#print axioms po_closed
#print axioms po_core_dual
#print axioms po_group
#print axioms po_common_group
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
