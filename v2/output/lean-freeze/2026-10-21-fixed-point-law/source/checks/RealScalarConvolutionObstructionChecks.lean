import Drk.Papers.NoFreeParameters.RealScalarConvolutionObstruction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Drk.FPL.RealScalarConvolutionObstruction

-- The compact even defect is the exact positive second moment, with no phase.
example (t : ℝ) : profile true t + profile true (-t) - 2 = 6*t^2 := by
  dsimp [profile]
  ring

-- The inverse-cubic defect is already positive at an interior real probe.
example : profile false (1/2) + profile false (-(1/2)) - 2 = (170/27 : ℝ) := by
  norm_num [profile]

-- Both signs are excluded in one real dimension by the same actual action;
-- no independent primitive response or reproduction premise is supplied.
example {Ω State : Type*} [MeasurableSpace Ω] (compact : Bool)
    (μ : Measure Ω) (label : Ω → Ball ℝ)
    (kernelIn : State → Ball ℝ → Ball ℝ → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal compact μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch :=
  no_branch_of_nontrivial compact μ label kernelIn extra next D

-- Arbitrary-dimensional carriers, arbitrary sampling spaces and measures.
example {E Ω State : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [MeasurableSpace Ω] (compact : Bool)
    (μ : Measure Ω) (label : Ω → Ball E)
    (kernelIn : State → Ball E → Ball E → ℝ)
    (extra : State → Prop) (next : State → State)
    (D : (proposal compact μ label kernelIn extra next).AdmittedDomain) :
    ¬ D.ReproductiveBranch :=
  no_branch_of_nontrivial compact μ label kernelIn extra next D

#print axioms profile_zero
#print axioms inverse_even_defect
#print axioms even_defect_nonneg
#print axioms even_defect_zero_iff
#print axioms coordinate_zero_of_origin_return
#print axioms no_four_probe_return
#print axioms ballKernel_nonzero
#print axioms no_ball_reproduction
#print axioms no_transition
#print axioms no_branch
#print axioms no_branch_of_nontrivial
