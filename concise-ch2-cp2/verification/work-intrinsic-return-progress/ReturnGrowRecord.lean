import ReturnGrowAlign
import ReturnGrowScale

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


/-- The generated solution records the same motion, the recovered
    calibration and the history readout. It also records the proofs'
    implications at arbitrary types, with their premises intact. -/
theorem gr_record (h : gr_return Q e o M) (n : Nat) :
    let K := Dual Q e true
    fold_record K n
      (gr_return Q e o M ∧ ex_joint Q e o M ∧ tr_mark Q e o M ∧
       (∀ x y, Radial Q e x → (M x y ↔ Projective.plus Q e e x y)) ∧
       (∀ x y z i j, gr_path M x i y → gr_path M x j z → (Same Q e y z ↔ i=j)) ∧
       (∀ x i, ∃ y, gr_past Q M x (i+1) y ∧ ¬ gr_past Q M x i y) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (a b : Y) (N : Y → Y → Prop),
         gr_return R a b N ↔ ex_joint R a b N) ∧
       (∀ (Y : Type) (L : Y → Y → Y → Prop), ir_table L →
         ((∃ G, Bridge (Links K) (Links L) G) ↔
          ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧ ir_carry H K L)) ∧
       (∀ j P, fold_record K j P ↔ P)) := by
  have g := gr_exact.mp h
  obtain ⟨b,c⟩ := ex_reconstruct g
  have r := ir_reproduce b c
  refine (ir_fold r n _).mpr ⟨h,g,ex_calibration g,fun _ _ rx => ex_successor g rx,
    fun _ _ _ _ _ p q => (gr_clock h p q).1,?_,fun _ _ _ _ _ => gr_exact,
    fun _ _ => gr_tables r,ir_fold r⟩
  intro x i
  obtain ⟨_,_,y,_,t,s,_⟩ := gr_grows h x i
  exact ⟨y,t,s⟩

/-- No choice of mark is needed in the statement. Each admitted
    compact table has its own growth motion and exact reproduction. -/
theorem gr_table (h : ir_table K) :
    ∃ e o M, gr_return (Links K) e o M ∧ Agree K (Dual (Links K) e true) ∧
      (∀ x n, ∃ z, gr_past (Links K) M x (n+1) z ∧ ¬ gr_past (Links K) M x n z) ∧
      (∀ n, fold_record K n (gr_return (Links K) e o M)) := by
  obtain ⟨e,o,g,c,v⟩ := id h
  obtain ⟨M,m⟩ := ex_marked.mpr ⟨g,c⟩
  have h' := gr_exact.mpr m
  refine ⟨e,o,M,h',v,?_,fun n => (ir_fold h n _).mpr h'⟩
  intro x i
  obtain ⟨_,_,y,_,t,s,_⟩ := gr_grows h' x i
  exact ⟨y,t,s⟩

#print axioms gr_record
#print axioms gr_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
