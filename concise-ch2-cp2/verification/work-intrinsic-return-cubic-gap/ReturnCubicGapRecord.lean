import ReturnCubicGapAgreement
import ReturnCubicGapTransfer
import ReturnCubicGapModel
import ReturnCubicGapFields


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

/-- Even without an external field, the laws admit a solution where
    the doubled unit eventually occurs in every batch, but never as a
    compact comparison. A root of two exists for the square test. -/
theorem cb_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o d : X) (A : Nat → X → Prop),
      rf_solution (Links K) e K L ∧ rf_law (Links K) e o ∧ Start (Links K) e f o ∧
      Plus (Links K) e f e e d ∧ cb_constructible (Links K) e f o d ∧
      (∃ b, Times (Links K) e f b b d) ∧ ¬ cb_target K e ∧ ¬ cb_cube (Links K) e f ∧
      (∃ m, ∀ n, m ≤ n → A n d) ∧ (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1))) ∧
      (∀ n, fold_record K n (¬ cb_target K e ∧ ¬ cb_cube (Links K) e f)) := by
  obtain ⟨X,K,L,e,f,o,d,A,r,law,s,h,_,add,no,squares,_,_,_,_,_,cover,steps⟩ := cb_model
  have p := r.spine
  have miss : ¬ cb_target K e := by
    rintro ⟨x,y,w,sum,hit⟩
    have sw := (p.incidence.projective_plus p.moves _ _ _).mp sum
    have eq := (Seed.moves p.incidence p.moves).single p.origin sw add
    exact no x y (eq ▸ hit)
  have frame : cx_frame K e (Links K) e f o := ⟨law,s,Eq,bridge_identity _,rfl⟩
  have gap := fun w => miss ((cb_frame h frame).mpr w)
  obtain ⟨m,up⟩ := cover _ (Release.single d)
  have two := cb_add (o:=o) cb_one cb_one add
  exact ⟨X,K,L,e,f,o,d,A,h,law,s,add,two,squares d (cb_real s two).1,miss,gap,
    ⟨m,fun n le => up n le d rfl⟩,fun n => ⟨(steps n).1,(steps n).2.1⟩,
    fun n => fold_write r n _ ⟨miss,gap⟩⟩

/-- Any solution with the specified reading has a counterexample to
    universality. Even one of its tables cannot be carried across. -/
theorem cb_obstruction (h : rf_solution Q e K L) (hit : cb_target K e) :
    ∃ (Y : Type) (R : Y → Y → Prop) (E : Y) (C D' : Y → Y → Y → Prop), rf_solution R E C D' ∧
      ¬ cb_target C E ∧ ∀ G : Y → X → Prop, (∀ y, ∃ x, G y x) → (∀ x, ∃ y, G y x) →
        (¬ ir_carry G C K) ∧ (¬ ir_carry G D' L) := by
  obtain ⟨Y,C,D',E,_,_,_,_,j,_,_,_,_,_,miss,_⟩ := cb_closed
  exact ⟨Y,_,E,C,D',j,miss,fun _ => cb_separate j h miss hit⟩

open Concise.ClaudeModel Concise.ClaudeModel.Fld

/-- The ground field here is used solely to construct a second example.
    No premise about the uniqueness or existence of a return table occurs. -/
theorem cb_distinct {B : Type} [Fld B] (real : ∀ a : B, a† = a)
    (sign : ∀ a : B, (∃ b, b*b=a) ∨ (∃ b, b*b= -a))
    (root : ∃ x : B, x*x*x = Fld.one + Fld.one) :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (E : Y)
      (K L : X → X → X → Prop) (C D' : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D' ∧ ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D') := by
  obtain ⟨Y,R,E,C,D',j,hit⟩ := cb_fields real sign root
  obtain ⟨X,Q,e,K,L,h,miss,bad⟩ := cb_obstruction j hit
  exact ⟨X,Y,Q,R,e,E,K,L,C,D',h,j,miss,hit,bad⟩

#print axioms cb_closed
#print axioms cb_obstruction
#print axioms cb_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
