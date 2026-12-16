import EnergySplit
import ReleaseConcrete
import ReleaseModel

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
open Release

/-- All square thresholds are crossed on this specific incomplete model. -/
theorem Euclid.all_thresholds :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    ∀ t, SquareValue (Links K) pe pf t → CrossesAt K pe pf t := by
  intro K t st
  exact (threshold_iff_mark (growing_pair Euclid.Complex).1).mpr (Euclid.mark_bound t st)

/-- An actual table, with no field parameter, simultaneously realizes
    growth, a cutoff for each positive floor and repeatable division
    of the reserve. Holding density fixed prevents continued funding. -/
theorem Euclid.release_energy :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let P := Links K
    WholeComparison K ∧ Expands K K ∧ (¬ Repeat.Law K pe pf po) ∧
    (∀ x u, SquareValue P pe pf x → SquareValue P pe pf u → ¬ Origin P u →
      ∃ n, ¬ CanPay P pe pf u (n+1) x) ∧
    ∀ κ, SquareValue P pe pf κ → ¬ Origin P κ →
      Finances K pe pf (fun _ x => SquareValue P pe pf x ∧ ¬ Origin P x)
        (fun c => ∃ ℓ τ, Thermal.Cell P pe pf τ κ ℓ c ∧ SquareValue P pe pf τ ∧ ¬ Origin P τ) ∧
      ∀ B S x, Batch S → (∃ j, S j) → B S x →
        (∀ τ, ¬ Finances K pe pf B (fun c => ∃ ℓ, Thermal.Cell P pe pf τ κ ℓ c)) ∧
        ∀ b, SquareValue P pe pf b → ¬ Origin P b →
          ¬ Finances K pe pf B (fun c => ∃ ℓ, SquareValue P pe pf ℓ ∧
            Times P pe pf c ℓ κ ∧ NormBelow P pe pf ℓ b) := by
  intro K P
  obtain ⟨w,_,g,_,_,_,fail⟩ := growing_incomplete
  have r := (growing_pair Euclid.Complex).1
  have cross : ∀ t, SquareValue P pe pf t → ¬ ¬ CrossesAt K pe pf t :=
    fun t st no => no (Euclid.all_thresholds t st)
  refine ⟨w,g,fail,fun _ _ => finite_energy r Euclid.mark_bound,?_⟩
  intro κ sk nk
  refine ⟨renewable r sk nk,?_⟩
  intro B S x fs inh start
  exact ⟨fun _ => fixed_stops r cross sk nk fs inh start,
    fun _ sb nb => unbounded_length r cross sk nk sb nb fs inh start⟩

#print axioms Euclid.all_thresholds
#print axioms Euclid.release_energy
end Concise.FieldModel
