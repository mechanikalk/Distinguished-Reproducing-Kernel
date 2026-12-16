import DualChartRaw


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

/-- Rechecking the binary datum on the table obtained from the interior
    is necessary and sufficient. The reverse uses only the reproduced
    incidence and relational return of that table. -/
theorem dc_binary :
    ir_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) := by
  constructor
  · rintro ⟨e,o,g,c⟩
    exact ⟨e,dc_exact g c⟩
  rintro ⟨_,eq,h⟩
  exact ir_relation.mpr ⟨_,eq,h⟩

/-- The recovered table records the input, the recovery laws and the
    finite-depth recording rule. -/
theorem dc_record (g : ir_base Q e o) (c : sc_cycle Q e o) (n : Nat) :
    let A := Dual Q e true
    let B := dc_rebuild Q e
    fold_record B n (ir_base Q e o ∧ sc_cycle Q e o ∧ dc_two Q e o ∧ dc_chart A e ∧
      Agree A B ∧ Equivalent Q (Links B) ∧ ir_table B ∧
      (ir_datum Q ↔ ∃ a, Equivalent Q (Links (dc_rebuild Q a)) ∧ ir_table (dc_rebuild Q a)) ∧
      (∀ m : Nat, ∀ P : Prop, fold_record B m P ↔ P)) := by
  obtain ⟨_,_,chart,two,agree⟩ := dc_outcome g c
  obtain ⟨eq,h⟩ := dc_exact g c
  exact (ir_fold h n _).mpr ⟨g,c,two,chart,agree,eq,h,dc_binary,ir_fold h⟩

/-- A witness with repeated names and strict growth, together with
    its separated representation supporting the simultaneous products. -/
theorem dc_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let A := Dual Q e true
      let B := dc_rebuild Q e
      ir_datum Q ∧ ¬ Thin Q ∧ dc_two Q e o ∧ dc_chart A e ∧ Agree A B ∧
      Equivalent Q (Links B) ∧ ir_table B ∧ Range.Unique A ∧
      (∀ n, ∃ m z, Growth.Stage A n m ∧ Growth.Seen A (Growth.Stage A (n+1)) m m z ∧
        ¬ Range.Hull A (Growth.Stage A n) z) ∧
      (∀ n, fold_record B n (ir_datum Q ∧ dc_two Q e o ∧ Agree A B ∧ ir_table B)) ∧
      ∃ (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
        (r : ReturnsAt L E F O), Bridge (Links B) (Links L) G ∧ ir_carry G B L ∧
        (∃ d, ordered_products r.spine d) ∧ (∃ i j, dc_phase (Links L) E O i j) := by
  obtain ⟨X,Q,e,o,g,c,bad,_,_,_,_,unique,_,grow,_⟩ := ir_example
  obtain ⟨_,_,chart,two,agree⟩ := dc_outcome g c
  obtain ⟨eq,h⟩ := dc_exact g c
  obtain ⟨_,_,Y,L,G,E,F,O,_,_,_,d,_,_,k,_,_,r,hist⟩ := rg_view h
  have orig : ir_datum Q := ⟨e,o,g,c⟩
  exact ⟨X,Q,e,o,orig,bad,two,chart,agree,eq,h,unique,grow,
    fun n => (ir_fold h n _).mpr ⟨orig,two,agree,h⟩,Y,L,G,E,F,O,r,d,k,
    ((dc_products r).mp hist).1,((dc_local r).mp hist).2⟩

#print axioms dc_binary
#print axioms dc_record
#print axioms dc_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
