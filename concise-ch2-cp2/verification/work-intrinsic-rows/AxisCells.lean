import AxisGrow
import AxisSelect

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


/-- A functional comparison can test the same growth by comparing
    iterated cells, with no quantification over transformations. -/
theorem cells_growth {B : X → X → X} (r : ReturnsAt (Entries B) e f o) :
    let K := Entries B
    (∀ S : X → Prop, Release.Batch S → (∃ y, S y) →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D f y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) ↔
    Concise.FieldModel.PhaseGrowth.SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x := by
  intro K
  refine ((growth_iff r).trans (steps_selection r)).trans ?_
  constructor
  · rintro ⟨roots,_,_,orth⟩
    exact ⟨(RootCell.symmetric_iff B r).mpr roots,distinct_cells r orth⟩
  rintro ⟨sym,asym⟩
  have roots := (RootCell.symmetric_iff B r).mp sym
  exact ⟨roots,RootCell.normalize B r roots asym⟩

/-- Between any two points related by an exact motion, the intermediate
    point is forced to differ from the endpoints whenever their rows differ. -/
theorem midpoint_fresh (m : Transport K M) (a : M x z) (b : M z y)
    (diff : ¬ SameRow (Links K) x y) :
    (¬ SameRow (Links K) x z) ∧ (¬ SameRow (Links K) z y) := by
  have h : SameRow (Links K) x z ↔ SameRow (Links K) z y := by
    have g := Transport.links m
    constructor
    · intro s t
      obtain ⟨u,ut⟩ := g.right t
      exact (g.edge a ut).symm.trans ((s u).trans (g.edge b ut))
    intro s t
    obtain ⟨u,tu⟩ := g.left t
    exact (g.edge a tu).trans ((s u).trans (g.edge b tu).symm)
  exact ⟨fun k => diff fun t => (k t).trans (h.mp k t),
    fun k => diff fun t => (h.mpr k t).trans (k t)⟩

#print axioms cells_growth
#print axioms midpoint_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
