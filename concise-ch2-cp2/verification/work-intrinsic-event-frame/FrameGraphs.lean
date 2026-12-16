import GlueModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)
open PhaseGrowth

/-- Recover the reciprocal graph from the links of the compact graph.
    The agreement includes the zero label at a pole. -/
theorem event_signed_graph (F : Type) [Fld F] (x y z : Pt F) :
    Dual (Links (Entries (compactPoint (F:=F)))) pe false x y z ↔ negPoint x y = z := by
  have eq := (ReflectionExamples.model_frame F).2
  exact (eq.dual pe false x y z).symm.trans (chart_negative F x y z)

/-- The same link relation also reconstructs the original compact graph. -/
theorem event_compact_graph (F : Type) [Fld F] (x y z : Pt F) :
    Dual (Links (Entries (compactPoint (F:=F)))) pe true x y z ↔ compactPoint x y = z := by
  have eq := (ReflectionExamples.model_frame F).2
  exact (eq.dual pe true x y z).symm.trans (compact_graph F x y z)

#print axioms event_signed_graph
#print axioms event_compact_graph
end Concise.FieldModel.EventFrame
