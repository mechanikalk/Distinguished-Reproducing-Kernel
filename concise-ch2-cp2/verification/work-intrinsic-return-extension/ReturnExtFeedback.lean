import ReturnExtSolution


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

/-- Recover the original incidence, the two measurements and the
    same synchronized rule on the rebuilt table's own incidence.
    This is pointwise agreement even with multiple names. -/
theorem ex_feedback (g : ir_base Q e o) (h : ex_sync Q e o) :
    let K := Dual Q e true
    Equivalent Q (Links K) ∧ ir_base (Links K) e o ∧ ex_sync (Links K) e o ∧
    (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
    Agree (Seed.Rebuild K) K ∧ ir_table K ∧
    Agree (ReadQ K) (Projective.quadrance Q e true) ∧
    Agree (ReadS K) (Projective.spread Q e true) := by
  have c := (ex_sync_iff g).mp h
  have s := (ir_read g c).1
  obtain ⟨b,t⟩ := ir_change s g c
  exact ⟨s,b,(ex_sync_iff b).mpr t,s.dual e,ir_fixed g c,ir_reproduce g c,ir_readings g c⟩

theorem ex_generated (g : ir_base Q e o) (h : ex_sync Q e o) (n : Nat) :
    let K := Dual Q e true
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
    (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
    ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z :=
  ir_growth (ir_reproduce g ((ex_sync_iff g).mp h)) n

/-- Readings, the criterion itself and its sound recording rule
    all have records in the same constructed table. -/
theorem ex_record (g : ir_base Q e o) (h : ex_sync Q e o) (n : Nat) :
    let K := Dual Q e true
    fold_record K n (ir_base Q e o ∧ ex_sync Q e o ∧
      (ex_sync Q e o ↔ sc_cycle Q e o) ∧
      (ir_datum Q ↔ ∃ a b, ir_base Q a b ∧ ex_sync Q a b) ∧
      Equivalent Q (Links K) ∧ ir_base (Links K) e o ∧ ex_sync (Links K) e o ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧ Agree (Seed.Rebuild K) K ∧
      (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)) := by
  obtain ⟨s,b,t,out,fix,k,_⟩ := ex_feedback g h
  exact (ir_fold k n _).mpr ⟨g,h,ex_sync_iff g,ex_input,s,b,t,out,fix,ir_fold k⟩

#print axioms ex_feedback
#print axioms ex_generated
#print axioms ex_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
