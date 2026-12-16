import IntrinsicRowsGrowth
import IntrinsicRowsRecord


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

/-- Every step keeps all previous comparisons. A fresh diagonal
    comparison gives a reading outside the entire previous radial hull. -/
theorem ir_growth (h : ir_table K) (n : Nat) :
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
    (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
    ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z := by
  obtain ⟨Y,R,G,E,F,O,d,_,st,_,k⟩ := ir_present h
  have r := (sx_dual st).1
  obtain ⟨u,su,top⟩ := Range.maximal r n
  obtain ⟨v,_,row,_⟩ := Release.rises r u
  obtain ⟨m,dm⟩ := d.right u
  obtain ⟨z,dz⟩ := d.right v
  have sm := (ir_stage_map d k n dm).mpr su
  have val := (k dm dm dz).mpr row
  refine ⟨fun _ _ _ sx sy sz => Growth.carries (fun _ _ _ => Iff.rfl) sx sy sz,?_,
    m,z,sm,⟨.inl sm,.inl sm,.inr ⟨m,m,sm,sm,val⟩,val⟩,?_⟩
  · rintro x ⟨y,sy,xy⟩
    exact ⟨y,.inl sy,xy⟩
  intro bad
  have a := (ir_hull_map d k (S:=Growth.Stage K n)
    (T:=Growth.Stage (Dual R E true) n) (fun dt => ir_stage_map d k n dt) dz).mp bad
  exact (Range.inflation r row).2 ((Range.principal r su top v).mp a)

theorem ir_generated (h : ir_table K) :
    Range.Unique K ↔ ∀ x, Range.Generated K x := by
  obtain ⟨Y,R,G,E,F,O,d,_,st,_,k⟩ := ir_present h
  exact (ir_unique_map d k).trans ((Range.unique_iff (sx_dual st).1).trans
    (ir_carry_all d (fun dx => ir_generated_map d k dx)).symm)

/-- An exact remaining condition for uniqueness of the nonempty
    radially closed fixed states. -/
theorem ir_bound (h : ir_table K) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      let A := Dual R E true
      Bridge (Links K) R G ∧ (∀ a b, SameRow R a b → a=b) ∧
      Start R E F O ∧ cl_datum A ∧ ir_carry G K A ∧
      (Range.Unique K ↔ ∀ z, SquareValue (Links A) E F z →
        ∃ m, Projective.Mark (Links A) E m ∧ NormBelow (Links A) E F z m) := by
  obtain ⟨Y,R,G,E,F,O,d,sep,st,rep,k⟩ := ir_present h
  exact ⟨Y,R,G,E,F,O,d,sep,st,sx_solution st rep,k,
    (ir_unique_map d k).trans (Range.unique_bound (sx_dual st).1)⟩

theorem ir_record (n : Nat) :
    ir_table K ↔ ∃ e o,
      let Q := Links K
      let P := fold_record K n
      P (ir_base Q e o) ∧ P (sc_cycle Q e o) ∧ P (Agree K (Dual Q e true)) ∧
      P (ir_table K) ∧ P (ir_datum Q) ∧
      P (Range.Unique K ↔ ∀ x, Range.Generated K x) ∧
      P (∀ m : Nat, ∀ B : Prop, fold_record K m B ↔ B) := by
  constructor
  · intro h
    have f := ir_fold h n
    obtain ⟨e,o,g,c,k⟩ := h
    have law : ir_table K := ⟨e,o,g,c,k⟩
    exact ⟨e,o,(f _).mpr g,(f _).mpr c,(f _).mpr k,(f _).mpr law,(f _).mpr ⟨e,o,g,c⟩,
      (f _).mpr (ir_generated law),(f _).mpr (ir_fold law)⟩
  rintro ⟨e,o,g,c,k,_⟩
  exact ⟨e,o,fold_read _ _ g,fold_read _ _ c,fold_read _ _ k⟩

#print axioms ir_growth
#print axioms ir_generated
#print axioms ir_bound
#print axioms ir_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
