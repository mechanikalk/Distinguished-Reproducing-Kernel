import ReturnExtModels
import ReturnExtFeedback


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

/-- One closed model with redundant point names. The same graph
    reproduces both tables with their actual output labels, grows
    strictly, and records the return test at every finite depth. -/
theorem ex_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let K := Dual Q e true
      ir_base Q e o ∧ ex_sync Q e o ∧ ¬ Thin Q ∧
      Equivalent Q (Links K) ∧ ex_sync (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
      (∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
        let A := Dual R E true
        Bridge Q R G ∧ IntrinsicChart A E F O ∧ PointLogic A ∧ cl_datum A ∧
        (∀ x, ∃ w, Temperature.Response A E F x 3 2 w) ∧
        ∃ u, mi_quarter (sx_dual st).1.spine u) ∧
      ∀ n, let S := Growth.Stage K n
           let T := Growth.Stage K (n+1)
           fold_record K n (ex_sync Q e o ∧ (ex_sync Q e o ↔ sc_cycle Q e o)) ∧
           (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
           (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
           ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z := by
  obtain ⟨X,Q,e,o,g,c,bad,_⟩ := ir_example
  have h := (ex_sync_iff g).mpr c
  obtain ⟨s,_,t,out,fix,k,_⟩ := ex_feedback g h
  obtain ⟨Y,R,G,E,F,O,st,d,_,_,_,_,_,chart,logic,full,heat,_,_,_,_,_,u,_⟩ :=
    ex_solution g h
  exact ⟨X,Q,e,o,g,h,bad,s,t,fix,out,
    ⟨Y,R,G,E,F,O,st,d,chart,logic,full,heat,_,u⟩,
    fun n => ⟨(ir_fold k n _).mpr ⟨h,ex_sync_iff g⟩,ex_generated g h n⟩⟩

#print axioms ex_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
