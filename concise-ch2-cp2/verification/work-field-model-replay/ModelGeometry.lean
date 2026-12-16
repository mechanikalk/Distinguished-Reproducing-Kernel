import ClaudeSource
import NativeIncidenceHeightEntry

/-! The unit, the row readings and the full comparisons for the user's field model. -/
set_option autoImplicit false
namespace Concise.ClaudeModel
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable (F : Type) [Fld F]

theorem model_readings :
    let I := (Q : Pt F → Pt F → Prop)
    let K := fun x y z => ∃ A, RowReading I pe x y A z ∧ ¬ ∃ V, Narrow I A V
    Equivalent I (Links K) ∧ (∀ a, AtUnit K a ↔ a=pe) ∧ IntrinsicChart K pe pf po ∧
    Agree K (HeightTable K) ∧ WithinHeight K ∧ FillsHeight K ∧ WholeComparison K :=
  geometry_from_incidence model_start

theorem model_cubic_agrees :
    let I := (Q : Pt F → Pt F → Prop)
    ∀ x y z, Dual I pe true x y z ↔
      ∃ A, RowReading I pe x y A z ∧ ¬ ∃ V, Narrow I A V := by
  obtain ⟨r,a⟩ := model_return F
  exact (incidence_reading_iff.mp
    ⟨r.datum,fun x y => (a x y).trans (datum_links r.datum x y)⟩).2

#print axioms model_readings
#print axioms model_cubic_agrees
end Concise.ClaudeModel
