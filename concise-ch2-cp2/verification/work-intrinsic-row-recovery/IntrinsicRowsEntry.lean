import IntrinsicRowsExpand
import IntrinsicRowsOperators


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

/-- Duplicate an off-axis name, preserving the table and all fixed states
    up to correspondence. -/
theorem ir_duplicate (h : cl_datum K) :
    ∃ (Q : Option X → Option X → Prop) (a b : Option X) (G : Option X → X → Prop),
      ir_base Q a b ∧ sc_cycle Q a b ∧ ¬ Thin Q ∧
      Bridge Q (Links K) G ∧ ir_carry G (Dual Q a true) K ∧
      (Range.Unique (Dual Q a true) ↔ Range.Unique K) := by
  obtain ⟨e,f,o,inpt⟩ := cl_unmarked.mp h
  obtain ⟨r,hist⟩ := pp_exact.mp inpt
  have t : RealizesTable (Links K) e f o K := ⟨r.datum,r.expand.edges⟩
  have st := (start_realizes.mp t).1
  have rep := (rl_history r).mpr hist
  obtain ⟨sym,ho,_,_,turn,test,_,_,bad⟩ := sc_copy_all st rep
  let Q := sc_thin_pull f (Links K)
  let G := fun x y => sc_thin_name f x=y
  have g : ir_base Q (some e) (some o) :=
    ⟨sym,ho,sc_copy_shift (sc_shift_of st),turn,test⟩
  have c := sc_copy_cycle st rep
  have d : Bridge Q (Links K) G := by
    refine ⟨fun x => ⟨_,rfl⟩,fun x => ⟨some x,rfl⟩,?_⟩
    intro x y a b dx dy
    change sc_thin_name f x=a at dx
    change sc_thin_name f y=b at dy
    subst a
    subst b
    exact Iff.rfl
  have p : DistinctAxis Q (some e) := ir_distinct g (ir_shorten g c).2
  have v := (ir_relax.mp (sc_base_of st)).2
  have s : DistinctAxis (Links K) e := ir_distinct v (ir_shorten v (sc_cycle_of st rep)).2
  have k : ir_carry G (Dual Q (some e) true) K := fun dx dy dz =>
    (ir_carry_dual p s d (show G (some e) e from rfl) true dx dy dz).trans (t.dual _ _ _).symm
  exact ⟨Q,_,_,G,g,c,bad,d,k,ir_unique_map d k⟩

/-- A closed example where the weaker tests genuinely add a solution,
    expansion is strict and there is a unique nonempty radially closed
    fixed state. The stronger unmodified law fails on these names. -/
theorem ir_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let A := Dual Q e true
      ir_base Q e o ∧ sc_cycle Q e o ∧ ¬ Thin Q ∧
      (¬ ∃ B, Equivalent Q (Links B) ∧ cl_datum B) ∧
      Equivalent Q (Links A) ∧ ir_table A ∧ Agree (Seed.Rebuild A) A ∧
      Range.Unique A ∧ (∀ x, Range.Generated A x) ∧
      (∀ n, ∃ m z, Growth.Stage A n m ∧ Growth.Seen A (Growth.Stage A (n+1)) m m z ∧
         ¬ Range.Hull A (Growth.Stage A n) z) ∧
      ∀ n, fold_record A n (ir_table A ∧ Range.Unique A) := by
  obtain ⟨X,K,e,f,o,r,u,_,j,_⟩ := Concise.FieldModel.PositiveExamples.positive_example_complex
  have h := (cl_return r).mpr (pp_exact.mpr ⟨r,(script_sign_history_iff r).mpr j⟩)
  obtain ⟨Q,a,b,_,g,c,bad,_,_,v⟩ := ir_duplicate h
  have law := ir_reproduce g c
  have unique := v.mpr u
  exact ⟨_,Q,a,b,g,c,bad,fun m => bad (ir_old.mp (sc_iff.mpr m)).1,(ir_read g c).1,
    law,ir_fixed g c,unique,(ir_generated law).mp unique,fun n => (ir_growth law n).2.2,
    fun n => (ir_fold law n _).mpr ⟨law,unique⟩⟩

#print axioms ir_duplicate
#print axioms ir_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
