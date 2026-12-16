import GlueModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EventFrame
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin)

variable {X : Type} {K T : X → X → X → Prop} {e f o c : X} {d : X → X}

/-- Move both inputs and keep the labels. If the resulting table
    returns at any marks, its unit and origin are already determined. -/
theorem pull_marks (r : ReturnsAt K e f o) (zero : d o=o)
    (pull : ∀ x y z, T x y z ↔ K (d x) (d y) z)
    (again : WholeComparison T) : ∃ g, ReturnsAt T e g o := by
  obtain ⟨e',g,o',t⟩ := comparison_one.mp again
  have col : K (d o') o e :=
    Range.copy_entry r (r.1.1 (d o')) (pair_zero_left r.spine (d o'))
      (square_zero_flip r.spine (pair_zero_left r.spine (d o')))
  have first : e'=e := datum_functional r.datum _ _ _ _ ((pull _ _ _).mp (t.1.1 o))
    (by rw [zero]; exact col)
  subst e'
  have old : T o o e := (pull o o e).mpr (by rw [zero]; exact r.1.1 o)
  have last : o=o' := t.spine.pin ((Temperature.ball_compact_unit t old).mp rfl)
  exact ⟨g,last.symm ▸ t⟩

/-- The rerun needs no agreement hypothesis with the initial table.
    The unmarked unit contact is preserved by the induced incidence
    map. Consequently every old diagonal label at the unit survives. -/
theorem pull_contact (r : ReturnsAt K e f o) (zero : d o=o)
    (onto : ∀ y, ∃ x, d x=y) (pull : ∀ x y z, T x y z ↔ K (d x) (d y) z)
    (again : WholeComparison T) :
    ContactUnit (Links K) (d e) ∧ (K (d e) (d e) c ↔ K e e c) := by
  obtain ⟨g,t⟩ := pull_marks r zero pull again
  have graph : Bridge (Links T) (Links K) (fun x y => d x=y) := by
    refine ⟨fun x => ⟨_,rfl⟩,onto,?_⟩
    rintro x y _ _ rfl rfl
    exact (RayCycle.compact_link t).symm.trans ((pull x y o).trans (RayCycle.compact_link r))
  have live := (unit_laws (links_tests t.datum)).2.1
  have contact := project_contact (fun h => links_swap h) graph (x:=e) rfl live
  have unit := (pole_pair r.spine (links_tests r.datum).1.geometry.anchor _).mp contact
  have old := r.spine.unit_pair (.inl rfl)
  exact ⟨contact,fun h => Range.copy_entry r h unit old,fun h => Range.copy_entry r h old unit⟩

#print axioms pull_marks
#print axioms pull_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EventFrame
