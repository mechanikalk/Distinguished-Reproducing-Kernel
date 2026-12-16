import ClaudeStart

/-! Existence of a source. The start conditions feed the existing equivalences, which return a
comparison table on the same plane together with the whole intrinsic chart. The only premise
left is the field itself. -/

set_option autoImplicit false
namespace Concise.ClaudeModel
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar (Partners)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable (F : Type) [Fld F]

theorem model_tests : DualTests (Q : Pt F → Pt F → Prop) pe pf po :=
  dual_tests_start.mpr model_start

/-- A comparison table with the plane's own incidence is a source. -/
theorem model_source :
    ∃ K : Pt F → Pt F → Pt F → Prop, OrbitSource K pe pf po ∧ Equivalent Q (Links K) :=
  orbit_sources.mpr (model_tests F)

/-- Measurements, arithmetic, the two truth values and their logic, with no source premise. -/
theorem model_chart :
    ∃ K : Pt F → Pt F → Pt F → Prop,
      IntrinsicChart K pe pf po ∧ PointLogic K ∧ Equivalent Q (Links K) := by
  obtain ⟨K, s, eq⟩ := model_source F
  exact ⟨K, s.intrinsic_chart, s.point_logic, eq⟩

/-- The compact cubic read from the plane's incidence returns exactly at the three marks. -/
theorem model_return :
    ReturnsAt (Dual (Q : Pt F → Pt F → Prop) pe true) pe pf po ∧
      Equivalent (Q : Pt F → Pt F → Prop) (Links (Dual Q pe true)) :=
  tests_return (model_tests F)

/-- That table is a whole solution: it matches every full reply to itself. -/
theorem model_whole : WholeComparison (Dual (Q : Pt F → Pt F → Prop) pe true) :=
  comparison_one.mpr ⟨_, _, _, (model_return F).1⟩

/-- The compact and noncompact tables are partners on the same marks. -/
theorem model_pair :
    Partners (Dual (Q : Pt F → Pt F → Prop) pe true) (Dual Q pe false) pe pf po :=
  tests_pair (model_tests F)

/-- The form of the statement that mentions no model: a source exists once a field does. -/
theorem source_exists (G : Type) [Fld G] :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X), OrbitSource K e f o :=
  let ⟨K, s, _⟩ := model_source G
  ⟨_, K, _, _, _, s⟩

#print axioms model_tests
#print axioms model_source
#print axioms model_chart
#print axioms model_return
#print axioms model_whole
#print axioms model_pair
#print axioms source_exists
end Concise.ClaudeModel
