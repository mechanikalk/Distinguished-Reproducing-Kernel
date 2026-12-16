import AxisReal
import AxisCells
import AxisAnchored
import AxisLocal
import AxisOperators

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.ScriptCheck
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
open NativeIncidencePlane (Origin)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed Continuity OrbitPlane OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes MotionTest Temperature Release PhaseGrowth

open ReversalAxis

/-- The growth criterion is expressed only in terms of motions and
    finite retained sets. The field occurs only in the model bridge. -/
theorem model_growth (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    (∀ S : Pt F → Prop, Release.Batch S → (∃ y, S y) →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D pf y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M pf x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) ↔ ComplexOverFixed F := by
  intro K
  exact (cells_growth (growing_pair F).1).trans (cell_selection F).symm

theorem unmarked_model (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    (∀ x y, (∃ D, Corresponds D K K ∧ Transport K D ∧ D x y) →
      ∃ M z, Corresponds M K K ∧ Transport K M ∧ M x z ∧ M z y) ↔ ComplexOverFixed F := by
  intro K
  have r := (growing_pair F).1
  exact ((local_iff r).trans (growth_iff r).symm).trans (model_growth F)

/-- This obstruction tests anchored batches only, at every choice
    of returning marks on the same real example. -/
theorem real_freeze :
    let K := Entries (compactPoint (F:=Euclid.Line))
    ∀ e f o, ReturnsAt K e f o →
    ¬ (∀ S : Pt Euclid.Line → Prop, Release.Batch S → S f →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D f y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) := by
  intro K e f o r grow
  exact (no_real_products Euclid.stable).2.2 (anchored_phase r grow)

theorem complex_growth :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    ReturnsAt K pe pf po ∧ Partners K (Dual Q pe false) pe pf po ∧
    WholeComparison K ∧ IntrinsicChart K pe pf po ∧ PointLogic K ∧
    Expands K K ∧ History.Continues K pe pf po ∧ Range.Unique K ∧
    (∀ S : Pt Euclid.Complex → Prop, Release.Batch S → (∃ y, S y) →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D pf y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M pf x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) ∧
    (∃ i j, Cycle.OrthogonalOutputs K i j) ∧
    ¬ Repeat.Law K pe pf po := by
  intro K
  obtain ⟨r,d,w,h,t,g,_⟩ := growing_pair Euclid.Complex
  have law := (model_growth _).mpr (complexification _ Euclid.stable)
  exact ⟨r,d,w,h,t,g,History.persistence r,Euclid.radial_unique.2.1,law,
    ((steps_selection r).mp ((growth_iff r).mp law)).2,Modulus.complex_witness.2.1⟩

/-- The motion growth statement itself is read at the first step and
    belongs to every inhabited radial fixed state of this model. -/
theorem growth_inside :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let P := ∀ S : Pt Euclid.Complex → Prop, Release.Batch S → (∃ y, S y) →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D pf y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M pf x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w
    VerifiedBit K P ∧ Range.Early K P := by
  intro K P
  have h : P := (model_growth _).mpr (complexification _ Euclid.stable)
  exact ⟨record_temperature _ h,early_complex _ h⟩

#print axioms model_growth
#print axioms unmarked_model
#print axioms real_freeze
#print axioms complex_growth
#print axioms growth_inside
end Concise.FieldModel.ScriptCheck
