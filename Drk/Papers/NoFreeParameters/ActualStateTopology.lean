import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
The ordinary product topology on every existing field of the implemented whole
state. It retains the internal kernel, determinant phase, direction, and all
indexed section functions. No fields are identified or discarded. In particular,
states with equal present sections but different carried phases remain distinct.

The topology is scoped so that the abstract presentation interface remains free
to use other State types/topologies. These continuity results concern finite
algebraic readouts of the carried fields; they do not assert continuity of a
spatial-derivative decoder for arbitrary pointwise-convergent sections.
-/

noncomputable section
namespace Drk.FPL.ActualStateTopology

open GlobalReturnSuccessor CarriedAnchorFrame CommutatorSelection Topology

variable {compact : Bool} {Index : Type*}

/-- A faithful record of all four existing whole-state fields. -/
-- Review role: SUPPORT | ActualStateTopology.fields
def fields (s : State compact Index) :
    Kernel × ℂ × Vec × (Index → sectionSpan compact) :=
  (s.kernelIn, s.phase, s.direction, s.content)

private theorem fields_injective : Function.Injective (fields (compact := compact) (Index := Index)) := by
  intro s t h
  cases s
  cases t
  simpa only [fields, Prod.mk.injEq, State.mk.injEq] using h

/-- Use ordinary pointwise/subtype topologies on sections and product topology
on the complete carried data. -/
scoped instance stateTopology : TopologicalSpace (State compact Index) :=
  TopologicalSpace.induced fields inferInstance

/-- Distinct whole states remain topologically distinguishable. -/
scoped instance stateT2Space : T2Space (State compact Index) :=
  fields_injective.isEmbedding_induced.t2Space

end Drk.FPL.ActualStateTopology
