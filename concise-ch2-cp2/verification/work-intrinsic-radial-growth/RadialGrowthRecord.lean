import RadialGrowthClosed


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

variable {S : X → Prop}

/-- A positive-depth record really has an occupied slot. At depth
    zero the definition only states P. -/
theorem rg_written (n : Nat) (P : Prop) (w : fold_record (rg_part K S) (n+1) P) :
    (∃ x, S x) ∧ P := by
  refine ⟨?_,fold_read _ _ w⟩
  obtain ⟨u,_⟩ := w
  exact ⟨u.val,u.property⟩

/-- At a fixed state of the two readings, having an actual record is
    equivalent to inhabitation and truth, and forces every point in. -/
theorem rg_record (h : ir_table K) (f : ∀ x, S x ↔ rg_update K S x) (n : Nat) (P : Prop) :
    fold_record (rg_part K S) (n+1) P ↔ (∀ x, S x) ∧ P := by
  constructor
  · intro w
    obtain ⟨live,p⟩ := rg_written n P w
    exact ⟨(rg_populated h).mp ⟨live,f⟩,p⟩
  rintro ⟨all,p⟩
  exact (ir_fold (rg_whole h all) _ _).mpr p

theorem rg_inhabited (h : ir_table K) (f : ∀ x, S x ↔ rg_update K S x) :
    (∃ P : Prop, fold_record (rg_part K S) 1 P) ↔ ∀ x, S x :=
  ⟨fun ⟨P,w⟩ => ((rg_record h f 0 P).mp w).1,
    fun all => ⟨True,(rg_record h f 0 True).mpr ⟨all,trivial⟩⟩⟩

/-- Every compact fixed state already has records of supplied proofs.
    Construct the records directly, without presuming that this state
    satisfies the full chart and motion law. -/
theorem rg_compact_record (h : ir_table K) (v : Range.Fixed K S) (n : Nat) (P : Prop) :
    fold_record (rg_part K S) n P ↔ P := by
  obtain ⟨e,o,_,_,_,_,_,_,row,ho,_⟩ := rg_view h
  obtain ⟨⟨x,sx⟩,down,close⟩ := (rg_fixed h).mp v
  have so := down o x sx (((rg_radial h).2.2.2.1 o).mp ho x)
  let O : Subtype S := ⟨o,so⟩
  let E : Subtype S := ⟨e,close _ _ _ so so (row o)⟩
  have zero : Origin (Links (rg_part K S)) O := by
    intro u edge
    exact ho _ (rg_send_edge (L:=rg_part K S) (p:=O) h Subtype.val (fun _ _ _ k => k) ho edge)
  have mark : ConstantRow (rg_part K S) O E := fun y => row y.val
  have diag (u : Subtype S) : ∃ w, rg_part K S u u w := by
    obtain ⟨d,k⟩ := rg_total h u.val u.val
    exact ⟨⟨d,close _ _ _ u.property u.property k⟩,k⟩
  exact ⟨fold_read _ _,ir_write zero mark diag _ _⟩

/-- Requiring the compact state to record its own *internal* law
    distinguishes it from merely recording the external law. -/
theorem rg_internal (h : ir_table K) (v : Range.Fixed K S) (n : Nat) :
    fold_record (rg_part K S) n (ir_table (rg_part K S)) ↔ ∀ x, S x :=
  (rg_compact_record h v n _).trans ⟨rg_restrict h v,rg_whole h⟩

theorem rg_fold_back (h : ir_table K) (f : ∀ x, S x ↔ rg_update K S x) (n : Nat) :
    let L := rg_part K S
    (∃ P : Prop, fold_record L 1 P) ↔
      fold_record L (n+1) (ir_table L ∧ (∀ m : Nat, ∀ P : Prop, fold_record L m P ↔ P) ∧
        (∀ x, S x ↔ rg_update K S x) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record L (m+1) P ↔ (∀ x, S x) ∧ P)) := by
  refine (rg_inhabited h f).trans ((Iff.intro ?_ And.left).trans (rg_record h f n _).symm)
  intro all
  have law := rg_whole h all
  exact ⟨all,law,ir_fold law,f,rg_record h f⟩

#print axioms rg_written
#print axioms rg_record
#print axioms rg_inhabited
#print axioms rg_compact_record
#print axioms rg_internal
#print axioms rg_fold_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
