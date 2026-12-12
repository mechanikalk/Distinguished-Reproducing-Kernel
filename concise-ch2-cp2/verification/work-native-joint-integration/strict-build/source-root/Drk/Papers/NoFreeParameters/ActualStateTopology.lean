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

/-- Every carried field is observed continuously in this topology. -/
-- Review role: BRIDGE | ActualStateTopology.continuous_fields
theorem continuous_fields : Continuous (fields (compact := compact) (Index := Index)) :=
  continuous_induced_dom

/-- The complete internal kernel is retained as a continuous field. -/
-- Review role: BRIDGE | ActualStateTopology.continuous_kernelIn
theorem continuous_kernelIn : Continuous (fun s : State compact Index => s.kernelIn) :=
  continuous_fields.fst

/-- The carried determinant phase is an observed, continuous coordinate. -/
-- Review role: BRIDGE | ActualStateTopology.continuous_phase
theorem continuous_phase : Continuous (fun s : State compact Index => s.phase) :=
  continuous_fields.snd.fst

/-- The anchor is a continuous field of the same state. -/
-- Review role: BRIDGE | ActualStateTopology.continuous_direction
theorem continuous_direction : Continuous (fun s : State compact Index => s.direction) :=
  continuous_fields.snd.snd.fst

/-- All indexed sections are retained with their pointwise topology. -/
-- Review role: BRIDGE | ActualStateTopology.continuous_content
theorem continuous_content : Continuous (fun s : State compact Index => s.content) :=
  continuous_fields.snd.snd.snd

private theorem continuous_companion :
    Continuous (fun s : State compact Index => companion s.phase s.direction) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun s : State compact Index => -s.phase * star (s.direction 1))
    exact continuous_phase.neg.mul ((continuous_apply 1).comp continuous_direction).star
  · change Continuous (fun s : State compact Index => s.phase * star (s.direction 0))
    exact continuous_phase.mul ((continuous_apply 0).comp continuous_direction).star

/-- The actual regenerated matrix is a continuous polynomial in its carried
phase and anchor; no continuity of section differentiation is needed. -/
-- Review role: BRIDGE | ActualStateTopology.continuous_stateGenerator
theorem continuous_stateGenerator :
    Continuous (fun s : State compact Index => stateGenerator s) := by
  simp only [stateGenerator, tangentGenerator_eq_pairBlock]
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun s : State compact Index =>
    s.direction i * star (companion s.phase s.direction j) -
      companion s.phase s.direction i * star (s.direction j))
  exact (((continuous_apply i).comp continuous_direction).mul
    ((continuous_apply j).comp continuous_companion).star).sub
      (((continuous_apply i).comp continuous_companion).mul
        ((continuous_apply j).comp continuous_direction).star)

/-- Compare the actual output's regenerated matrix with any fixed base return.
This supplies continuity of the relative-return readout without assuming it. -/
-- Review role: BRIDGE | ActualStateTopology.continuous_relativeReadout
theorem continuous_relativeReadout (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (fun y : Kernel × State compact Index => stateGenerator y.2 * B) :=
  (continuous_stateGenerator.comp continuous_snd).mul continuous_const

end Drk.FPL.ActualStateTopology
