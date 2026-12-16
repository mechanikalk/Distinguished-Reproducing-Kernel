import AllStructure
import GeometricTests
import LiveDomain
import WitnessedDifference

/-!
Compare the symmetry of the entire state to the symmetry detectable
from its responses alone. These statements use no preservation of
entries through a limit as a premise.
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

def Complete (K : Table X) (e : X) : Prop :=
  ∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z

def Gap (K : Table X) (e : X) : Prop :=
  ∃ U, Script (Links K) e U ∧ ¬ ∃ z, Intersects (Links K) e U z

/-- The second state is presented by incidence and its unit, together
with every individual response and their common comparison table. -/
def System (K : Table X) (e : X) : Moves X :=
  fun D => (Bridge (Links K) (Links K) D ∧ D e e) ∧
    (∀ U, Script (Links K) e U → Sym (Redo K e U) D) ∧ Sym (Common.Shared K e) D

/-- Asking if a response in isolation gains an extra symmetry is a
different test from computing the symmetry of the entire system. -/
def NoNew (K L : Table X) : Prop := ∀ D, Sym L D → Sym K D

section
variable (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
include r h

theorem system_iff (D : X → X → Prop) : System K e D ↔ Sym K D := by
  constructor
  · exact fun g => (SymmetryTest.graph_iff r).mpr g.1
  · intro g
    exact ⟨(SymmetryTest.graph_iff r).mp g,fun _ s => Common.forward r (Repeat.response r h s) g,
      Common.forward r (Repeat.simultaneous r h) g⟩

theorem system_relations (I : Type) (P : (I → X) → Prop) :
    Structural (System K e) P ↔ Structural (Sym K) P :=
  ⟨fun p D d => p D ((system_iff r h D).mpr d),fun p D d => p D ((system_iff r h D).mp d)⟩

theorem system_recovery (D : X → X → Prop) : Recover (System K e) D ↔ Sym K D := by
  constructor
  · rintro ⟨cov,all⟩
    exact (recover_sym K D).mp ⟨cov,fun I P p => all I P ((system_relations r h I P).mpr p)⟩
  · intro d
    exact ⟨d.1,fun _ _ p => p D ((system_iff r h D).mpr d)⟩

/-- A single allowed reconstruction which has no endpoint becomes
strictly more symmetric when considered on its own. -/
theorem gap_adds_symmetry (gap : Gap K e) :
    (∃ U, Script (Links K) e U ∧ ∃ D, Sym (Redo K e U) D ∧ ¬ Sym K D) ∧
    ∃ D, Sym (Common.Shared K e) D ∧ ¬ Sym K D := by
  obtain ⟨U,s,bad⟩ := gap
  exact ⟨⟨U,s,Repeat.extra r h (Repeat.response r h s) bad⟩,
    Repeat.extra r h (Repeat.simultaneous r h) (fun all => bad (all U s))⟩

/-- No second iteration, prescribed surviving cell or endpoint is assumed. -/
theorem no_new_iff : NoNew K (Common.Shared K e) ↔ ¬ ¬ Complete K e := by
  constructor
  · intro a missing
    obtain ⟨D,g,no⟩ := Repeat.extra r h (Repeat.simultaneous r h) missing
    exact no (a D g)
  · exact fun nn D => ((Repeat.shared_symmetries r h).mpr nn D).mp

theorem all_relations_iff :
    SameRelations K (Common.Shared K e) ↔ ¬ ¬ Complete K e := by
  apply all_iff.trans
  exact ⟨fun s => (no_new_iff r h).mp (fun D => (s D).mpr),
    fun nn D => ((Repeat.shared_symmetries r h).mpr nn D).symm⟩

theorem witnessed_complete :
    Witnessed K (Common.Shared K e) ↔ Complete K e :=
  (witnessed_iff r h).trans (Repeat.fixed_hits r h)

theorem symmetry_on_outputs :
    MovesOutput (Common.Shared K e) ↔ Complete K e :=
  (moves_output_iff r h).trans (Repeat.fixed_hits r h)

theorem one_join :
    (∃ z, Output (Common.Shared K e) z ∧ HasRow (Common.Shared K e) z) ↔ Complete K e :=
  (one_reuse_iff r h).trans (Repeat.fixed_hits r h)

theorem complete_recovery (c : Complete K e) :
    Exact K (Common.Shared K e) ∧
    ∀ U, Script (Links K) e U → Exact K (Redo K e U) ∧
      ∃ z, Intersects (Links K) e U z ∧ ∀ w, Intersects (Links K) e U w → w=z := by
  have a := (Repeat.fixed_hits r h).mpr c
  have law := (Repeat.criterion K).mpr ⟨r,h,a⟩
  refine ⟨exact_of_agree a,?_⟩
  intro U s
  obtain ⟨z,t,_,un⟩ := Repeat.hits law s
  exact ⟨exact_of_agree (Repeat.returns law s),z,t,un⟩

theorem with_decoder (rows : Repeat.ReadRows (Links K)) (c : Complete K e) :
    ∃ i, Pressure (Links K) e f i := by
  have law := (Repeat.criterion K).mpr ⟨r,h,(Repeat.fixed_hits r h).mpr c⟩
  obtain ⟨i,b⟩ := Common.full (Repeat.full_of_rows law rows)
  exact ⟨i,pressure_iff.mpr b.intrinsic.inputs⟩

end

#print axioms system_iff
#print axioms system_relations
#print axioms system_recovery
#print axioms gap_adds_symmetry
#print axioms no_new_iff
#print axioms all_relations_iff
#print axioms witnessed_complete
#print axioms symmetry_on_outputs
#print axioms one_join
#print axioms complete_recovery
#print axioms with_decoder
end Concise.FieldModel.SymmetryReview
