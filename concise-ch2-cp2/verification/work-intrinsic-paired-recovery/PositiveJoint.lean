import PositiveConstruct
import PositiveHeat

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

/-- Read only the original table. No marks, field operations,
    weights, temperatures, roots, motion or dimension are parameters. -/
def positive_joint (K : X → X → X → Prop) :=
  (∃ x y u v, K x y u ∧ K y x v ∧ u≠v) ∧
    ∃ b e, (∀ x, K b x e) ∧ positive_ladder K e

theorem positive_joint_iff (r : ReturnsAt K e f o) :
    positive_joint K ↔ positive_four K e f o ∧ positive_ladder K e := by
  constructor
  · rintro ⟨asym,b,u,row,law⟩
    have eq := datum_functional r.datum _ _ _ _ (row o) (positive_column r b)
    exact ⟨positive_construct r asym,eq ▸ law⟩
  rintro ⟨test,law⟩
  exact ⟨positive_asymmetric r test,_,_,r.1.1,law⟩

theorem positive_selection (r : ReturnsAt K e f o) :
    positive_joint K ↔
      (∃ x, ordered_grows K x) ∧
      ∀ a, Adjoint (Links K) e f a a → SquareValue (Links K) e f a ∨
        ∃ b, Plus (Links K) e f a b o ∧ SquareValue (Links K) e f b := by
  refine (positive_joint_iff r).trans ?_
  exact ((and_congr (positive_four_iff r) (positive_ladder_iff r)).trans and_comm).trans
    ((and_congr (ordered_heat_axis r).symm Iff.rfl).trans (ordered_thermal_iff r))

theorem positive_phase (r : ReturnsAt K e f o) (joint : positive_joint K) :
    ordered_cycle K :=
  (ordered_cycle_iff r).mpr ((ordered_expansion r).mp ((positive_selection r).mp joint).1).2

/-- The same raw diagonal condition supplies all the represented
    roots needed for the fixed scalars. The phase comes from combining
    it with the positive four-cell calculation. -/
theorem positive_cycle_iff (r : ReturnsAt K e f o) :
    positive_joint K ↔ ordered_cycle K ∧ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) := by
  constructor
  · intro j
    exact ⟨positive_phase r j,(positive_ladder_iff r).mp ((positive_joint_iff r).mp j).2⟩
  rintro ⟨cycle,heat⟩
  obtain ⟨i,j,outputs⟩ := (Cycle.roots r).mpr ((ordered_cycle_iff r).mp cycle)
  obtain ⟨x,y,xy,yx⟩ := outputs.1
  exact ⟨⟨x,y,i,j,xy,yx,(Cycle.orientations r outputs).1⟩,o,e,r.1.1,(positive_ladder_iff r).mpr heat⟩

theorem positive_complete (r : ReturnsAt K e f o) (rep : positive_return K e f) :
    positive_joint K ↔ positive_ladder K e :=
  (positive_joint_iff r).trans ⟨And.right,fun h => ⟨positive_restrict r rep,h⟩⟩

#print axioms positive_joint
#print axioms positive_joint_iff
#print axioms positive_selection
#print axioms positive_phase
#print axioms positive_cycle_iff
#print axioms positive_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
