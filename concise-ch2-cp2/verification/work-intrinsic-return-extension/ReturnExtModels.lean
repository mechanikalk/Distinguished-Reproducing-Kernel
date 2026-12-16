import ReturnExtIndependent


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

/-- In the constructed real model, the two returns separately
    succeed, but there is no common stage. Even the two-class
    test for symmetric tables holds. -/
theorem ex_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      ir_base Q e o ∧ ex_independent Q e o ∧ ex_once Q ∧ mi_two Q ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (¬ ∃ u, mi_quarter r.spine u) ∧ ¬ mi_common Q ∧
      ¬ ex_sync Q e o ∧ ¬ ex_twice Q ∧ ¬ ir_datum Q := by
  obtain ⟨X,K,e,f,o,r,_,heat,sym⟩ := Concise.FieldModel.PositiveReal.positive_real_example
  have st := dual_tests_start.mp (links_tests r.datum)
  have g := ir_relax.mp (sc_base_of st)
  have du := nx_partner r
  have rep := (ex_independent_iff r).mpr heat
  have h := (ex_thermal r).mpr heat
  have two := (mi_count du).mpr ((mi_signs du).mpr ((ordered_heat_signs r).mp heat).2)
  have no : ¬ ex_sync (Links K) e o := fun t => sym ((ex_synchronized r).mp t).1
  have nt : ¬ ex_twice (Links K) := fun t => no ((ex_sync_law r).mpr t)
  exact ⟨X,K,e,f,o,r,g.2,rep,h,two,heat,fun u => no ((ex_difference r).mpr ⟨rep,u⟩),
    fun c => nt (ex_repeat r h c),no,nt,
    fun q => nt (ex_datum.mp (ir_old.mpr ⟨g.1,q⟩)).2⟩

/-- The earlier expanding model has the opposite obstruction.
    Both product laws hold but the independent returns fail. -/
theorem ex_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      ir_base Q e o ∧ sx_return Q e ∧ Expands K K ∧ History.Continues K e f o ∧
      mi_common Q ∧ (∃ u, mi_quarter r.spine u) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ mi_two Q ∧ ¬ ex_once Q ∧ ¬ ex_independent Q e o ∧ ¬ ex_sync Q e o := by
  obtain ⟨X,K,_,e,f,o,r,_,ex,cont,prod,dec,miss,st,g,t,_⟩ := mi_gap
  have no : ¬ ex_independent (Links K) e o := by
    intro h
    obtain ⟨w,test⟩ := (ex_independent_iff r).mp h e
    exact miss w test
  exact ⟨X,K,e,f,o,r,(ir_relax.mp (sc_base_of st)).2,sx_return_of st,ex,cont,
    (mi_common_iff r).mpr ⟨e,g⟩,(mi_quarter_full r).mpr prod,dec,miss,t,
    fun h => no ((ex_independent_iff r).mpr (ex_heat r h)),no,fun h => no (ex_weaken h)⟩

#print axioms ex_real
#print axioms ex_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
