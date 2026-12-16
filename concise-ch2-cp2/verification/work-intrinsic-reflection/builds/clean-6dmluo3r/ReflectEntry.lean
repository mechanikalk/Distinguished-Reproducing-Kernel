import ReflectModels
import ReflectUnique

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- An unmarked comparison of even these two functions would already
   identify the incidences, independently of the chosen phase. -/
theorem distinct_operations (m n : Nat) :
    let s := tower (Concise.FieldModel.ReflectionExamples.modelStage Concise.FieldModel.Extension) m
    let t := tower (Concise.FieldModel.ReflectionExamples.modelStage Concise.FieldModel.Ground) n
    ¬ ∃ D : s.1 → t.1 → Prop, (∀ x, ∃ u, D x u) ∧ (∀ u, ∃ x, D x u) ∧
      ∀ x y z u v w, D x u → D y v → D z w → (s.2.val.1 x y=z ↔ t.2.val.1 u v=w) := by
  rintro s t ⟨D,l,r,h⟩
  exact Concise.FieldModel.ReflectionExamples.disjoint_towers m n D
    (compare_edges s.2.val.1 t.2.val.1 D l r h)

theorem exists_selection :
    (∃ (X : Type) (F : X → X → X) (e f o : X), Test F e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ exists_marks
  constructor
  · rintro ⟨_,F,_,_,_,w⟩
    exact ⟨_,F,_,_,_,(criterion F).mp w⟩
  rintro ⟨_,F,_,_,_,w⟩
  exact ⟨_,F,_,_,_,(criterion F).mpr w⟩

theorem recorded_selection :
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T (
        (∃ (X : Type) (F : X → X → X) (e f o : X), Test F e f o) ↔
        ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G)) :=
  record_in_solutions _ exists_selection

theorem recorded_at (s : Stage) (n : Nat) :
    let t := tower s n
    let K := Entries t.2.val.1
    VerifiedBit K (LocalReturn t.2.val.1 t.2.val.2.1 t.2.val.2.2.1 t.2.val.2.2.2 ∧ WholeComparison K) ∧
    VerifiedBit K (Test t.2.val.1 t.2.val.2.1 t.2.val.2.2.1 t.2.val.2.2.2 ↔ matched s) ∧
    VerifiedBit K (ClosedTable (Entries (tower s (n+1)).2.val.1) ↔ matched s) ∧
    (VerifiedBit K (Balance (Links K) t.2.val.2.1) ↔ matched s) := by
  intro t K
  have r := (local_iff _).mp t.2.property
  have v := r.source.verified
  have agree := (at_stage s n).2.2.1
  exact ⟨(v _).mpr ⟨t.2.property,advance_whole t⟩,
    (v _).mpr ((stage_test t).trans agree),(v _).mpr (eventual s n),
    (v _).trans ((balance_iff r.source.diagonal.tests).trans agree)⟩

#print axioms distinct_operations
#print axioms exists_selection
#print axioms recorded_selection
#print axioms recorded_at
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
