import RadialGrowthSteps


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

/-- Simultaneous growth and recovery, starting from the binary
    conditions. No field, generating bound or separate dual is given. -/
theorem rg_outcome (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    ir_table A ∧ Equivalent Q (Links A) ∧ Agree (Seed.Rebuild A) A ∧
    (∀ a, (∃ x, A x x a) ↔ ∃ y, rg_other A y a) ∧
    (∀ n : Nat, ∃ y a, Range.Hull A (Growth.Stage A (n+1)) y ∧ rg_other A y a ∧
      ¬ Range.Hull A (Growth.Stage A (n+1)) a) ∧
    (∀ S, (∀ x y, S y → Range.Precedes A x y → S x) ∧ ir_table (rg_part A S) ↔ ∀ x, S x) ∧
    (∀ S, ((∃ x, S x) ∧ (∀ x, S x ↔ rg_update A S x)) ↔ ∀ x, S x) ∧
    (∀ S, (∀ x, S x ↔ rg_update A S x) →
      ((∃ P : Prop, fold_record (rg_part A S) 1 P) ↔ ∀ x, S x)) ∧
    (Range.Unique A ↔ ir_table (rg_part A (Range.Generated A))) := by
  have h := ir_reproduce g c
  exact ⟨h,(ir_read g c).1,ir_fixed g c,rg_labels h,rg_unfinished h,fun _ => rg_substate h,
    fun _ => rg_populated h,fun _ => rg_inhabited h,rg_reentry h⟩

/-- The entire law and the rules which recover it can be read
    back from inside the nonempty fixed state, at every finite depth. -/
theorem rg_solution (h : ir_table K) (S : X → Prop) (n : Nat) :
    let L := rg_part K S
    (Range.Fixed K S ∧ ir_table L) ↔
      (∀ x, S x ↔ rg_update K S x) ∧
      fold_record L (n+1) (ir_table L ∧ ir_table K ∧
        (∀ T, ((∃ x, T x) ∧ (∀ x, T x ↔ rg_update K T x)) ↔ ∀ x, T x) ∧
        (∀ T, Range.Fixed K T ∧ ir_table (rg_part K T) ↔ ∀ x, T x) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record L m P ↔ P)) := by
  constructor
  · intro both
    have law := both.2
    exact ⟨((rg_equiv h).mpr both).2,(ir_fold law _ _).mpr
      ⟨law,h,fun _ => rg_populated h,fun _ => rg_exact h,ir_fold law⟩⟩
  rintro ⟨f,w⟩
  exact (rg_equiv h).mp ⟨(rg_written n _ w).1,f⟩

/-- The original binary condition can be recovered from records on
    its computed table. The converse reads just the first two records. -/
theorem rg_binary (n : Nat) :
    ir_datum Q ↔ ∃ e o,
      let A := Dual Q e true
      let P := fold_record A (n+1)
      P (ir_base Q e o) ∧ P (sc_cycle Q e o) ∧
      P (Equivalent Q (Links A)) ∧ P (Agree (Seed.Rebuild A) A) ∧
      P (∀ S, (∀ x y, S y → Range.Precedes A x y → S x) ∧ ir_table (rg_part A S) ↔ ∀ x, S x) ∧
      P (∀ S, ((∃ x, S x) ∧ (∀ x, S x ↔ rg_update A S x)) ↔ ∀ x, S x) ∧
      P (∀ S, (∀ x, S x ↔ rg_update A S x) →
        ((∃ B : Prop, fold_record (rg_part A S) 1 B) ↔ ∀ x, S x)) ∧
      P (∀ m : Nat, ∀ B : Prop, fold_record A m B ↔ B) := by
  constructor
  · rintro ⟨e,o,g,c⟩
    obtain ⟨h,v,k,_,_,part,up,live,_⟩ := rg_outcome g c
    have put := ir_fold h (n+1)
    exact ⟨e,o,(put _).mpr g,(put _).mpr c,(put _).mpr v,(put _).mpr k,
      (put _).mpr part,(put _).mpr up,(put _).mpr live,(put _).mpr (ir_fold h)⟩
  rintro ⟨e,o,g,c,_⟩
  exact ⟨e,o,fold_read _ _ g,fold_read _ _ c⟩

/-- A hypothesis-free, strictly growing witness to all three tests. -/
theorem rg_example :
    ∃ (X : Type) (K : X → X → X → Prop),
      ir_table K ∧ Range.Unique K ∧
      ir_table (rg_part K (Range.Generated K)) ∧
      (∀ n, ∃ x y a, Growth.Stage K n x ∧ Growth.Seen K (Growth.Stage K (n+1)) x x a ∧
        ¬ Range.Hull K (Growth.Stage K n) a ∧ Range.Hull K (Growth.Stage K 1) y ∧ rg_other K y a) ∧
      (∀ S, ((∃ x, S x) ∧ (∀ x, S x ↔ rg_update K S x)) ↔ ∀ x, S x) ∧
      ∀ n, fold_record K n (ir_table K ∧ Range.Unique K ∧
        ∀ T, Range.Fixed K T ∧ ir_table (rg_part K T) ↔ ∀ x, T x) := by
  obtain ⟨X,Q,e,o,_,_,_,_,_,h,_,u,_⟩ := ir_example
  exact ⟨X,_,h,u,(rg_reentry h).mp u,fun n => (rg_steps h n).2,fun _ => rg_populated h,
    fun n => (ir_fold h n _).mpr ⟨h,u,fun _ => rg_exact h⟩⟩

#print axioms rg_outcome
#print axioms rg_solution
#print axioms rg_binary
#print axioms rg_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
