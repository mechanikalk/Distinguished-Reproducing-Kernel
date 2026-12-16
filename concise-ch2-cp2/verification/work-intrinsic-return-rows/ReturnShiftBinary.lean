import ReturnShiftDual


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

variable {L : X → X → X → Prop}

/-- Retain just the zero test in each cell. -/
def sh_bin (K : X → X → X → Prop) (e o x y z : X) :=
  (K x y o ∧ z=o) ∨ (¬ K x y o ∧ z=e)

/-- A table whose zero readings are precisely its links keeps its
    links after binary collapse, provided it has a unique empty row
    and a contact at the unit. -/
theorem sh_bin_law (test : ∀ x y, K x y o ↔ Links K x y)
    (pin : ∀ x, Origin (Links K) x ↔ x=o) (hit : ∃ a, Links K e a) :
    Equivalent (Links (sh_bin K e o)) (Links K) ∧
    (∀ z w, ConstantRow (sh_bin K e o) z w ↔ z=o ∧ w=e) ∧
    (∃ a b, sh_bin K e o a b e) ∧ (∃ a b, sh_bin K e o a b o) := by
  obtain ⟨a,ea⟩ := hit
  have zero := (pin o).mpr rfl
  have ne : e≠o := fun eq => (pin e).mpr eq a ea
  have row (z w : X) : ConstantRow (sh_bin K e o) z w ↔ z=o ∧ w=e := by
    constructor
    · intro h
      have we := ((h o).resolve_left (fun k => zero z (links_swap ((test z o).mp k.1)))).2
      refine ⟨(pin z).mp ?_,we⟩
      intro y zy
      have wo := ((h y).resolve_right (fun k => k.1 ((test z y).mpr zy))).2
      exact ne (we.symm.trans wo)
    rintro ⟨rfl,rfl⟩ y
    exact .inr ⟨fun k => zero y ((test _ _).mp k),rfl⟩
  have base := (row o e).mpr ⟨rfl,rfl⟩
  have direct (x y : X) : KernelEdges (sh_bin K e o) x y ↔ Links K x y := by
    constructor
    · rintro ⟨z,w,cell,h⟩
      have zo := ((row z w).mp h).1
      exact (test _ _).mp (cell.resolve_right (fun k => ne (k.2.symm.trans zo))).1
    exact fun xy => ⟨o,e,.inl ⟨(test _ _).mpr xy,rfl⟩,base⟩
  refine ⟨?_,row,⟨o,o,base o⟩,⟨e,a,.inl ⟨(test _ _).mpr ea,rfl⟩⟩⟩
  intro x y
  exact ⟨fun h => h.elim (direct x y).mp (fun t => links_swap ((direct y x).mp t)),
    fun xy => .inl ((direct x y).mpr xy)⟩

theorem sh_bin_old (r : ReturnsAt K e f o) :
    Equivalent (Links (sh_bin K e o)) (Links K) ∧
    (∀ z w, ConstantRow (sh_bin K e o) z w ↔ z=o ∧ w=e) ∧
    (∃ a b, sh_bin K e o a b e) ∧ (∃ a b, sh_bin K e o a b o) := by
  obtain ⟨a,_,ea⟩ := r.source.1.unit_contact r.source.self_read
  exact sh_bin_law (fun _ _ => compact_link r)
    (fun _ => ⟨r.spine.pin,fun eq => eq.symm ▸ r.spine.origin⟩) ⟨a,ea⟩

theorem sh_bin_new (du : Partners K L e f o) :
    Equivalent (Links (sh_bin L e o)) (Links L) ∧
    (∀ z w, ConstantRow (sh_bin L e o) z w ↔ z=o ∧ w=e) ∧
    (∃ a b, sh_bin L e o a b e) ∧ (∃ a b, sh_bin L e o a b o) := by
  have r := datum_returns_at du.1
  have p := r.spine
  have n := negate_bridge p
  obtain ⟨a,_,ea⟩ := r.source.1.unit_contact r.source.self_read
  obtain ⟨v,va⟩ := n.right a
  refine sh_bin_law ?_ ?_ ⟨v,(sh_col du va e).mpr ea⟩
  · intro x y
    obtain ⟨b,yb⟩ := n.left y
    exact (sh_fix du yb x (.inl ⟨p.origin,p.origin⟩)).trans
      ((compact_link r).trans (sh_col du yb x).symm)
  intro x
  constructor
  · intro hz
    apply p.pin
    intro b xb
    obtain ⟨y,yb⟩ := n.right b
    exact hz y ((sh_col du yb x).mpr xb)
  rintro rfl y oy
  obtain ⟨b,yb⟩ := n.left y
  exact p.origin b ((sh_col du yb _).mp oy)

#print axioms sh_bin
#print axioms sh_bin_law
#print axioms sh_bin_old
#print axioms sh_bin_new
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
