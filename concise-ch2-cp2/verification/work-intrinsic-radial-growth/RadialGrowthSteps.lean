import RadialGrowthRecord
import RadialGrowthHeatUnit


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

/-- All compact diagonals have an interior source in the first radial
    hull. This doesn't assert its presence in the raw first stage. -/
theorem rg_first (h : ir_table K) (k : K x x a) :
    ∃ y, Range.Hull K (Growth.Stage K 1) y ∧ rg_other K y a := by
  obtain ⟨e,o,row,zero,test,go,_⟩ := rg_cross h
  obtain ⟨y,_,_,_,_,_,m⟩ := go x a k
  have start : Growth.Stage K 1 e := .inr ⟨o,o,zero,zero,row o⟩
  exact ⟨y,⟨e,start,((test y a).mp m).1⟩,m⟩

/-- Strict growth of the compact history with a simultaneous
    reproduction of the new diagonal comparison across the two forms. -/
theorem rg_steps (h : ir_table K) (n : Nat) :
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
    ∃ x y a, S x ∧ Growth.Seen K T x x a ∧ ¬ Range.Hull K S a ∧
      Range.Hull K (Growth.Stage K 1) y ∧ rg_other K y a := by
  obtain ⟨old,_,x,a,sx,seen,out⟩ := ir_growth h n
  obtain ⟨y,hy,v⟩ := rg_first h seen.2.2.2
  exact ⟨old,x,y,a,sx,seen,out,hy,v⟩

/-- A radially closed finite stage can never already be the entire
    state. A hyperbolic reading of an old point escapes each such stage. -/
theorem rg_unfinished (h : ir_table K) (n : Nat) :
    let T := Range.Hull K (Growth.Stage K (n+1))
    ∃ y a, T y ∧ rg_other K y a ∧ ¬ T a := by
  obtain ⟨_,_,y,a,_,_,fresh,⟨z,sz,le⟩,v⟩ := rg_steps h (n+1)
  exact ⟨y,a,⟨z,Growth.later (Nat.succ_le_succ (Nat.zero_le n)) sz,le⟩,v,fresh⟩

theorem rg_thermal_return (h : ir_table K) :
    let B := rg_part K (Range.Generated K)
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      let A := Dual R E true
      Bridge (Links K) R G ∧ (∀ a b, SameRow R a b → a=b) ∧
      Start R E F O ∧ cl_datum A ∧ ir_carry G K A ∧
      (∀ a b : Nat, 1 ≤ b → (rg_decays A E F a b ↔ ir_table B ∧ b<a)) ∧
      (rg_decays A E F 2 1 ↔ ir_table B) := by
  obtain ⟨Y,R,G,E,F,O,d,sep,st,cl,k,all,one⟩ := rg_thermal h
  exact ⟨Y,R,G,E,F,O,d,sep,st,cl,k,fun a b hb =>
    (all a b hb).trans (and_congr (rg_reentry h) Iff.rfl),one.trans (rg_reentry h)⟩

theorem rg_joint (h : ir_table K) :
    let S := Range.Generated K
    (Range.Unique K ↔ ir_table (rg_part K S)) ∧
    (ir_table (rg_part K S) ↔ ∀ x, S x → (∃ y, Links K x y) → ∃ y, S y ∧ Links K x y) ∧
    (ir_table (rg_part K S) ↔ ∀ y a, S y → rg_other K y a → S a) ∧
    (ir_table (rg_part K S) ↔ ∀ x, S x ↔ rg_update K S x) ∧
    (∃ e, (∃ o, ConstantRow K o e) ∧ (ir_table (rg_part K S) ↔ ∀ x, rg_cools K e x)) ∧
    ∀ n, ir_table (rg_part K S) ↔ fold_record (rg_part K S) n (ir_table (rg_part K S)) := by
  have v := rg_generated_fixed h
  have key := rg_reentry h
  obtain ⟨e,mark,_,cool⟩ := rg_cooling h
  exact ⟨key,key.symm.trans (rg_contact_unique h),key.symm.trans (rg_dual_unique h),
    ⟨fun l => ((rg_equiv h).mpr ⟨v,l⟩).2,fun f => ((rg_equiv h).mp ⟨v.1,f⟩).2⟩,
    ⟨e,mark,key.symm.trans cool⟩,fun n => (rg_compact_record h v n _).symm⟩

#print axioms rg_first
#print axioms rg_steps
#print axioms rg_unfinished
#print axioms rg_thermal_return
#print axioms rg_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
