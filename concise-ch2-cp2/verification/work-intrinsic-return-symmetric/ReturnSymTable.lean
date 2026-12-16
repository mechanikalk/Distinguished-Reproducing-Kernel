import ReturnSymCubeOnly
import ReturnSymGrowth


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

/-- A constant row and a test using the two distinguished columns
    it determines. All the atoms of this test are table entries. -/
def sy_table (K : X → X → X → Prop) :=
  ∃ o e, (∀ x, K o x e) ∧ sy_cube_columns K e o

theorem sy_table_iff (r : ReturnsAt K e f o) : sy_table K ↔ cl_full K := by
  refine ⟨?_,fun full => ⟨o,e,r.1.1,(sy_cube_columns_iff r).mpr full⟩⟩
  rintro ⟨b,c,row,test⟩
  have ec := datum_functional r.datum _ _ _ _ (row o) (positive_column r b)
  subst c
  have ob : Origin (Links K) b := by
    intro y by'
    have eq := datum_functional r.datum _ _ _ _ (row y) ((compact_link r).mpr by')
    exact r.spine.unit (eq.symm ▸ r.spine.origin)
  obtain rfl := r.spine.pin ob
  exact (sy_cube_columns_iff r).mp test

theorem sy_exact : cl_datum K ↔ WholeComparison K ∧ sy_table K := by
  apply cl_exact.trans
  constructor
  · rintro ⟨w,full⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨w,(sy_table_iff r).mpr full⟩
  rintro ⟨w,test⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨w,(sy_table_iff r).mp test⟩

theorem sy_expand (r : ReturnsAt K e f o) (test : sy_table K) :
    (∃ D, ordered_products r.spine D) ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w :=
  nr_expand r ((nr_history r).mpr (cl_history r ((sy_table_iff r).mp test)))

theorem sy_table_growth (r : ReturnsAt K e f o) :
    sy_table K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T :=
  (sy_table_iff r).trans (cl_finite_iff r)

theorem sy_table_pair (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    sy_table K ↔ sy_pair K h :=
  (sy_table_iff r).trans (sy_pair_iff r nh).symm

#print axioms sy_table
#print axioms sy_table_iff
#print axioms sy_exact
#print axioms sy_expand
#print axioms sy_table_growth
#print axioms sy_table_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
