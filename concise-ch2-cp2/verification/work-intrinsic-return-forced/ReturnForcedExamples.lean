import ReturnForcedRun
import ReturnExcModels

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


/-- The same sparse input, exact incidence, both formulas, a common
    unit and expansion from every singleton can hold without the
    stronger condition, even when every paired crossing is available. -/
theorem fj_gap_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop),
      fj_cell Q e o K ∧ WholeComparison K ∧ Agree K (Dual Q e true) ∧
      Agree (sh_table K) (Dual Q e false) ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∀ D T, sc_pair Q D T → ge_cross Q e D T) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      (¬ ∀ x, ∃ T, cl_larger K (fun z => z=e ∨ z=x) T) ∧
      ¬ cl_star K e ∧ ¬ fj_twice Q e o ∧ ¬ fj_datum Q ∧ ¬ ∃ u A B, fj_run Q u A B := by
  obtain ⟨X,Q,e,o,M,p,c,bad⟩ := ex_cycle_gap
  have chart := ex_order.mpr ⟨p,c⟩
  have d := tr_chart_iff.mp ⟨M,chart⟩
  obtain ⟨K,h⟩ := fj_weak.mpr d
  obtain ⟨k,_,w,u,pos,neg⟩ := fj_answers h
  obtain ⟨f,r⟩ := fj_witness k w
  have no : ¬ fj_datum Q := by
    intro t
    have clean : ∀ x, ¬ Q x x :=
      fun x z => Polar.clean r.spine (geometry r).2.1 x ((kp_seen k x x).mp z)
    obtain ⟨a,b,N,g⟩ := uf_return.mp ⟨fj_equiv.mp t,clean⟩
    exact bad ⟨a,b,N,gr_exact.mp g⟩
  have j := fj_repeat h
  exact ⟨X,Q,e,o,K,h,w,pos,neg,u,c,cl_single r,
    fun a => no (j.1.mpr (j.2.2.2.mpr a)),fun a => no ((fj_gap h).1.mpr a),
    fun a => no (j.1.mpr a),no,fun a => no (fj_solution.mpr a)⟩

/-- A closed, enumerable solution with arbitrarily deep records
    of the solution criterion and the remaining two-step test. -/
theorem fj_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      fj_datum Q ∧ fj_run Q e K L ∧ (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
      ∀ n m, fold_record K n (fold_record L m
        (fj_datum Q ∧ fj_run Q e K L ∧ fj_run (Links K) e K L ∧ fj_run (Links L) e K L ∧
          (∀ (Y : Type) (R : Y → Y → Prop), fj_datum R ↔ ∃ i A B, fj_run R i A B) ∧
          (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y) (B : Y → Y → Y → Prop),
            fj_cell R i j B → (fj_datum R ↔ fj_twice R i j)) ∧
          (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  obtain ⟨X,Q,e,K,L,h,num,_⟩ := po_size_closed
  have g := fj_run_iff.mpr h
  have t := (fj_again g).1
  obtain ⟨_,_,k,l⟩ := (fj_selection t).mp g
  exact ⟨X,Q,e,K,L,t,g,num,k,l,fj_record g⟩

#print axioms fj_gap_closed
#print axioms fj_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
