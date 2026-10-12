import Drk.Papers.NoFreeParameters.ActualStateTopology

noncomputable section
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.ActualStateTopology
open scoped Drk.FPL.ActualStateTopology

#print axioms continuous_fields
#print axioms continuous_kernelIn
#print axioms continuous_phase
#print axioms continuous_direction
#print axioms continuous_content
#print axioms continuous_stateGenerator
#print axioms continuous_relativeReadout

-- Equal current kernels, anchors, and every indexed section do not collapse
-- opposite carried determinant phases. The whole-state topology separates
-- these two configurations by disjoint open neighbourhoods on either branch.
example (compact : Bool) :
    let s := seedState compact Unit 1 (![1, 0] : Vec)
    let t := seedState compact Unit (-1) (![1, 0] : Vec)
    s.kernelIn = t.kernelIn ∧ s.direction = t.direction ∧ s.content = t.content ∧
      ∃ V W : Set (State compact Unit), IsOpen V ∧ IsOpen W ∧
        s ∈ V ∧ t ∈ W ∧ Disjoint V W := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  apply t2_separation
  intro h
  have hphase := congrArg (fun s : State compact Unit => s.phase) h
  norm_num [seedState] at hphase

-- The actual-output relative matrix readout is continuous without assuming
-- continuity of spatial differentiation on arbitrary pointwise section limits.
example (compact : Bool) :
    Continuous (fun y : Kernel × State compact Unit =>
      stateGenerator y.2 * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) :=
  continuous_relativeReadout _
