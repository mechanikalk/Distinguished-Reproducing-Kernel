import HistoryModel
import RangeReturn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release

/-- No field or analytic premise remains in this instance. -/
theorem Euclid.radial_unique :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    WholeComparison K ∧ Range.Unique K ∧ (∀ x, Range.Generated K x) ∧
      Range.Early K (WholeComparison K) ∧ Range.Early K (Range.Unique K) ∧
      (∀ S : Pt Euclid.Complex → Prop, (∃ y, S y) →
        (∀ x, Growth.Step K S x ↔ S x) → ∀ x, Range.Hull K S x) ∧
      (∃ S : Pt Euclid.Complex → Prop, S pe ∧ ¬ S pf ∧ ∀ x, Growth.Step K S x ↔ S x) := by
  intro K
  have law := Euclid.thermal.1
  have whole := Euclid.history.1
  have unique := (Range.unique_bound law).mpr Euclid.mark_bound
  exact ⟨whole,unique,(Range.unique_iff law).mp unique,(Range.early_iff law _).mpr whole,
    (Range.early_iff law _).mpr unique,(Range.unique_raw law).mp unique,(Range.raw law).2⟩

theorem Euclid.every_history :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    ∀ S : Pt Euclid.Complex → Prop, Batch S →
      ∃ n, ∀ j, n ≤ j → ∀ A : Nat → Pt Euclid.Complex → Prop, (∃ a, A 0 a) →
        (∀ k a b, A k a → K a a b → A (k+1) b) →
        ∃ m, A (j+2) m ∧ ∀ x, S x → ∃ w u, Weight K pe pf x 2 w ∧
          Times (Links K) pe pf m w u ∧ NormBelow (Links K) pe pf pe u := by
  intro K S fs
  exact Range.uniform Euclid.thermal.1 fs (fun x _ => Euclid.radial_unique.2.2.1 x)

theorem early_constructed (P : Prop) (p : P) : Range.Early constructedTable P :=
  Range.record_early P p _ _ constructed_whole

theorem early_complex (P : Prop) (p : P) :
    Range.Early (Entries (compactPoint (F:=Euclid.Complex))) P :=
  Range.record_early P p _ _ Euclid.history.1

theorem recorded_uniqueness :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let claim := WholeComparison K ∧ Range.Unique K
    VerifiedBit constructedTable claim ∧ VerifiedBit K claim ∧
      Range.Early constructedTable claim ∧ Range.Early K claim := by
  intro K claim
  have proof : claim := ⟨Euclid.radial_unique.1,Euclid.radial_unique.2.1⟩
  exact ⟨verify_proof _ proof,record_temperature _ proof,early_constructed _ proof,early_complex _ proof⟩

#print axioms Euclid.radial_unique
#print axioms Euclid.every_history
#print axioms early_constructed
#print axioms early_complex
#print axioms recorded_uniqueness
end Concise.FieldModel
