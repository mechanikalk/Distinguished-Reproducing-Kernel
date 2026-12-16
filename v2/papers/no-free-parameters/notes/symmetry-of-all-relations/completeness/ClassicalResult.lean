import ResponseSymmetry

/-!
Ordinary classical logic, separated from the proofs with empty dependency lists.
The table S in this module is specifically the common response.
-/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Concise.FieldModel.SymmetryReview
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open Projective (Mark)
open EdgeTest
open Driven Common

variable {X : Type} {K : Table X} {e f o : X}

theorem classical_no_new (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) :
    NoNew K (Common.Shared K e) ↔ Complete K e := by
  rw [no_new_iff r h]
  exact ⟨Classical.byContradiction,fun c n => n c⟩

theorem classical_shared (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) :
    SameRelations K (Common.Shared K e) ↔ Complete K e := by
  rw [all_relations_iff r h]
  exact ⟨Classical.byContradiction,fun c n => n c⟩

/-- The same result if we compare separately with every reconstruction. -/
theorem classical_each (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) :
    (∀ U, Script (Links K) e U → NoNew K (Redo K e U)) ↔ Complete K e := by
  constructor
  · intro test U s
    apply Classical.byContradiction
    intro miss
    obtain ⟨D,g,b⟩ := Repeat.extra r h (Repeat.response r h s) miss
    exact b (test U s D g)
  · intro c U s D d
    exact (((complete_recovery r h c).2 U s).1.symmetry D).mpr d

theorem classical_decoder (r : ReturnsAt K e f o) : Repeat.ReadRows (Links K) := by
  apply (Repeat.read_iff r).mpr
  refine ⟨fun _ _ n => Classical.byContradiction n,?_⟩
  exact ⟨fun p => Classical.choose p.property,fun p => (Classical.choose_spec p.property).1⟩

/-- No surviving comparison, second-return premise, or given row decoder.
The three front-end hypotheses and the specified response still matter. -/
theorem classical_selection (reports : Repeat.Reports K e o) (edges : LocalEdges K e f)
    (orbit : OrbitEquation K e f o) (same : SameSym K (Common.Shared K e)) :
    Complete K e ∧ Exact K (Common.Shared K e) ∧
    Repeat.Law K e f o ∧ ∃ i, Pressure (Links K) e f i := by
  have r := Repeat.local_geometry reports orbit edges
  have c := (classical_shared r reports).mp (all_iff.mpr same)
  have back := (complete_recovery r reports c).1
  exact ⟨c,back,(Repeat.criterion K).mpr ⟨r,reports,back.back⟩,
    with_decoder r reports (classical_decoder r) c⟩

#print axioms classical_no_new
#print axioms classical_shared
#print axioms classical_each
#print axioms classical_decoder
#print axioms classical_selection
end Concise.FieldModel.SymmetryReview
