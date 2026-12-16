import ReturnLanguageExact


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

/-- The original table law, its incidence translation, both signs
    and the proof-recording rule are themselves recorded. -/
theorem ptl_fold (h : ptl_sentence Q) :
    ∃ e o, let K := Dual Q e true
      fc_basis Q e o ∧ ptl_table K ∧ Equivalent Q (Links K) ∧
      ∀ n, fold_record K n (ptl_sentence Q ∧ ptl_sentence (Links K) ∧
        Agree (ptl_compact Q e) K ∧ Agree (ptl_hyperbolic Q e) (Dual Q e false) ∧
        Agree (ReadQ K) (ptl_cpq Q e) ∧ Agree (ReadS K) (ptl_cps Q e) ∧
        (∀ (Y : Type) (R : Y → Y → Prop), ptl_sentence R ↔ ir_datum R) ∧
        (∀ (Y : Type) (T : Y → Y → Y → Prop), ptl_table T ↔ ir_table T) ∧
        (∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
          (ptl_sentence (Links T) ↔ ptl_cells T)) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)) := by
  obtain ⟨e,o,b⟩ := (show fc_sentence Q from h)
  obtain ⟨k,l,r,_,_,_,q,s⟩ := ptl_fix b
  have t := ptl_table_iff.mp k
  exact ⟨e,o,b,k,l,fun n => (ir_fold t n _).mpr
    ⟨h,r,ptl_cp b,ptl_ch b,q,s,fun _ _ => ptl_datum,fun _ _ => ptl_table_iff,
      fun _ _ => ptl_loop,ir_fold t⟩⟩

/-- On the separated chart this gives whole comparison, the
    short cell test, finite relational extension and both operators. -/
theorem ptl_solution (h : ptl_sentence Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let K := Dual R E true
      let L := Dual R E false
      Bridge Q R G ∧ Partners K L E F O ∧ WholeComparison K ∧ ptl_cells K ∧
        (∀ S : Y → Prop, Batch S → (∃ y, S y) → ∃ T, cl_larger K S T) ∧
        ct_pair (sx_dual st).1.spine ∧ ptl_sentence (Links K) ∧ ptl_table K := by
  obtain ⟨e,o,b⟩ := (show fc_sentence Q from h)
  obtain ⟨Y,R,G,E,F,O,st,d,_,_,_,_,du,_,_,k,_,_,_,pair,_⟩ := fc_solution b
  obtain ⟨w,c⟩ := ptl_return.mp (ir_table_iff.mp k)
  exact ⟨Y,R,G,E,F,O,st,d,du,w,c,(ptl_growth w).mp c,pair,(ptl_loop w).mpr c,
    ptl_table_iff.mpr (ir_table_iff.mp k).2⟩

theorem ptl_example :
    ∃ (X : Type) (Q : X → X → Prop), ptl_sentence Q ∧ ¬ Thin Q ∧
      ∃ e o, fc_basis Q e o ∧ ptl_table (Dual Q e true) ∧
        (∀ a, ptl_bit Q e a ↔ a=o ∨ a=e) ∧
        (∀ P : Prop, (∃ x, ptl_bit Q e x ∧ (P ↔ x=e)) ↔ P ∨ ¬ P) := by
  obtain ⟨X,Q,e,o,h,_,bad,_⟩ := fc_example
  exact ⟨X,Q,(show fc_sentence Q from ⟨e,o,h⟩),bad,e,o,h,(ptl_fix h).1,
    ptl_values h,ptl_readable h⟩

#print axioms ptl_fold
#print axioms ptl_solution
#print axioms ptl_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
