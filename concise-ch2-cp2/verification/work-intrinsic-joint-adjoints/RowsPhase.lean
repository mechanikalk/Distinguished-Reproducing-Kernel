import RowsInternal
import RowsJoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.RowField
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d i j k l m x y z w u v t : X}

open ClaudeModel ClaudeModel.Fld Rows RowsSpan
local notation "Ax" => {q : X // Radial (Links K) e q}

open RowsGraph EventFrame

open PhaseGrowth FrameBridge ClaudeModel.RingFast
open Probes (Entries)
open CycleForms SectionGlue Release ClaudeModel.SixPhase

open Cycle
/-- Read the central square directly on the two axial outputs.
    No comparison model or coordinate columns are required. -/
theorem rows_graph_phase {F : Type} [Fld F] {S : X → F → Prop} (r : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S) :
    CentreRoots K ↔ ∃ a : F, a*a= -𝟙 ∧ a†= -a := by
  have p := r.spine
  have unit := rows_graph_unit p s
  have zero := rows_graph_zero p s
  refine (Cycle.roots r).symm.trans ?_
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨aj,m,n⟩ := (Cycle.output_iff r).mp h
    obtain ⟨a,sa⟩ := (s.1 u).mp aj.radial
    have sv := (rows_graph_arithmetic p s sa sa v).2.2.mp aj
    have sk : a† = -a := neg_unique (rows_graph_single p s
      ((rows_graph_arithmetic p s sa sv o).1.mp n) zero)
    have pro := rows_graph_single p s ((rows_graph_arithmetic p s sa sv e).2.1.mp m) unit
    rw [sk,mul_neg] at pro
    exact ⟨a,(neg_neg _).symm.trans (congrArg Neg.neg pro),sk⟩
  rintro ⟨a,sq,sk⟩
  obtain ⟨u,su⟩ := s.2.1 a
  obtain ⟨v,sv⟩ := s.2.1 (a†)
  refine ⟨u,v,(Cycle.output_iff r).mpr ⟨(rows_graph_arithmetic p s su su v).2.2.mpr sv,
    (rows_graph_arithmetic p s su sv e).2.1.mpr ?_,(rows_graph_arithmetic p s su sv o).1.mpr ?_⟩⟩
  · rw [sk,mul_neg,sq,neg_neg]
    exact unit
  rw [sk,addN]
  exact zero

#print axioms rows_graph_phase
end Concise.FieldModel.RowField
