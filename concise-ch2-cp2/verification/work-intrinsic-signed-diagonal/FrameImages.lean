import FrameNativeFixed
import FrameContact

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameJoint
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Origin)
open Release RayCycle SignedFrame
variable {X : Type} {K T : X → X → X → Prop} {D : X → X → Prop}
variable {e f o x y z u v w a b c : X}

/-- Both positions are filled independently from a common relation.
    Re-running the old comparison test makes every choice consistent. -/
theorem images_read (r : ReturnsAt K e f o)
    (pull : ∀ x y z, T x y z ↔ ∃ a b, D x a ∧ D y b ∧ K a b z)
    (again : WholeComparison T) :
    (∀ x, ∃ y, D x y) ∧
    ∀ x y a b, D x a → D y b → ∀ z, T x y z ↔ K a b z := by
  obtain ⟨_,_,_,law⟩ := comparison_one.mp again
  constructor
  · intro x
    obtain ⟨a,b,_,db,_⟩ := (pull _ _ _).mp (law.1.1 x)
    exact ⟨b,db⟩
  intro x y a b xa yb z
  refine ⟨fun tz => ?_,fun h => (pull _ _ _).mpr ⟨_,_,xa,yb,h⟩⟩
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨c,_,k,_⟩ := Polar.dual_value p anc ab true a b
  have old := (ag _ _ _).mpr k
  have now := (pull _ _ _).mpr ⟨_,_,xa,yb,old⟩
  exact datum_functional law.datum _ _ _ _ now tz ▸ old

theorem images_pin (r : ReturnsAt K e f o) (zero : D o o)
    (pull : ∀ x y z, T x y z ↔ ∃ a b, D x a ∧ D y b ∧ K a b z)
    (again : WholeComparison T) : ∃ g, ReturnsAt T e g o := by
  obtain ⟨total,read⟩ := images_read r pull again
  obtain ⟨e',g,o',t⟩ := comparison_one.mp again
  obtain ⟨w,h⟩ := total o'
  have col : K w o e :=
    Range.copy_entry r (r.1.1 w) (pair_zero_left r.spine w)
      (square_zero_flip r.spine (pair_zero_left r.spine w))
  have first : e'=e := datum_functional r.datum _ _ _ _
    ((read _ _ _ _ h zero _).mp (t.1.1 o)) col
  subst e'
  have old : T o o e := (read o o _ _ zero zero _).mpr (r.1.1 o)
  have last : o=o' := t.spine.pin ((Temperature.ball_compact_unit t old).mp rfl)
  exact ⟨g,last.symm ▸ t⟩

theorem images_unit (r : ReturnsAt K e f o) (zero : D o o)
    (onto : ∀ y, ∃ x, D x y)
    (pull : ∀ x y z, T x y z ↔ ∃ a b, D x a ∧ D y b ∧ K a b z)
    (again : WholeComparison T) :
    (∀ x u v, D x u → D x v → SameRow (Links K) u v) ∧
    (∀ u, D e u → ∀ c, K u u c ↔ K e e c) := by
  obtain ⟨total,read⟩ := images_read r pull again
  obtain ⟨g,t⟩ := images_pin r zero pull again
  have graph : Bridge (Links T) (Links K) D :=
    ⟨total,onto,fun xa yb => (compact_link t).symm.trans
      ((read _ _ _ _ xa yb o).trans (compact_link r))⟩
  refine ⟨fun _ _ _ => graph.same_row,?_⟩
  intro u eu c
  have live := (unit_laws (links_tests t.datum)).2.1
  have contact := project_contact (fun h => links_swap h) graph eu live
  have unit := (pole_pair r.spine (links_tests r.datum).1.geometry.anchor _).mp contact
  have old := r.spine.unit_pair (.inl rfl)
  exact ⟨fun h => Range.copy_entry r h unit old,fun h => Range.copy_entry r h old unit⟩

#print axioms images_read
#print axioms images_pin
#print axioms images_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameJoint
