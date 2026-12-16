import ReturnBasisConsequences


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

/-- The reconstructed table need only pass its own return test and
    reproduce the original incidence to recover the entire binary input. -/
theorem rb_binary :
    rb_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  rb_equiv.trans dc_binary

theorem rb_fold (h : rb_constraints Q e o)
    (gap : ¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) (n : Nat) :
    let B := dc_rebuild Q e
    fold_record B n (rb_datum Q ∧ rb_constraints Q e o ∧ (¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) ∧
      (¬ ∀ x, rb_still Q x) ∧
      Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧ (∀ x, ¬ Q x x) ∧
      sc_cycle Q e o ∧ sc_repeat Q e o ∧ dc_two Q e o ∧
      Agree (Dual Q e true) B ∧ Equivalent Q (Links B) ∧ ir_table B ∧
      (rb_datum Q ↔ ∃ a, Equivalent Q (Links (dc_rebuild Q a)) ∧ ir_table (dc_rebuild Q a)) ∧
      (∀ m : Nat, ∀ P : Prop, fold_record B m P ↔ P)) := by
  have moves := (rb_gap h).1.mp gap
  obtain ⟨z,fixed,clean,rep,_,two,_,agree,eq,t⟩ := rb_joint h moves
  exact (ir_fold t n _).mpr ⟨⟨gap,e,o,h⟩,h,gap,moves,z,fixed,clean,(rb_previous h moves).2,
    rep,two,agree,eq,t,rb_binary,ir_fold t⟩

/-- A closed example with repeated names. The same marks give a
    witnessed change, the unique stationary point and two phases. -/
theorem rb_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let A := Dual Q e true
      let B := dc_rebuild Q e
      rb_datum Q ∧ rb_constraints Q e o ∧ ¬ Thin Q ∧
      (∃ M N t, sc_pair Q M N ∧ M e t ∧ Q t e ∧ ¬ Q e e) ∧
      Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧ dc_two Q e o ∧
      dc_chart A e ∧ Agree A B ∧ Equivalent Q (Links B) ∧ ir_table B ∧ Range.Unique A ∧
      (∀ n, ∃ m z, Growth.Stage A n m ∧ Growth.Seen A (Growth.Stage A (n+1)) m m z ∧
        ¬ Range.Hull A (Growth.Stage A n) z) ∧
      (∀ n, fold_record B n (rb_datum Q ∧ Origin Q o ∧ dc_two Q e o ∧ ir_table B)) := by
  obtain ⟨X,Q,e,o,g,c,bad,_,_,_,_,unique,_,grow,_⟩ := ir_example
  obtain ⟨moves,h⟩ := rb_marked.mpr ⟨g,c⟩
  obtain ⟨z,fixed,_,_,_,two,chart,agree,eq,t⟩ := rb_joint h moves
  have input : rb_datum Q := rb_motion.mpr ⟨moves,e,o,h⟩
  exact ⟨X,Q,e,o,input,h,bad,rb_witness g c,z,fixed,two,chart,agree,eq,t,unique,grow,
    fun n => (ir_fold t n _).mpr ⟨input,z,two,t⟩⟩

#print axioms rb_binary
#print axioms rb_fold
#print axioms rb_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
