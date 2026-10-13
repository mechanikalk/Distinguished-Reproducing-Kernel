import Drk.Papers.NoFreeParameters.OctonionicConvolutionReturn

noncomputable section
open MeasureTheory Drk.DRK
open Drk.FPL.OctonionicBoundaryObstruction
open Drk.FPL.OctonionicCubicEndpoint
open Drk.FPL.OctonionicConvolutionReturn

#print axioms no_transition
#print axioms no_branch
#print axioms no_interior_transition
#print axioms no_interior_branch
#print axioms no_compact_transition
#print axioms compact_admitted_empty
#print axioms no_compact_branch

-- The endpoint applies directly to the existing generic constructor, with
-- arbitrary carried state and successor, not just a separately defined action.
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → Horizontal) (hK : kernel ≠ 0)
    (kernelIn : S → Horizontal → Horizontal → Horizontal)
    (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal kernel hK μ label octMul
      kernelIn extra next).AdmittedDomain) : ¬ D.ReproductiveBranch :=
  no_branch μ label kernelIn extra next D

-- Prior production already rules out a single admitted state, without
-- assuming a separate forward reproductive branch.
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → Horizontal)
    (kernelIn : S → Horizontal → Horizontal → Horizontal)
    (extra : S → Prop) (next : S → S)
    (D : (proposal μ label kernelIn extra next).AdmittedDomain) (s : S) :
    ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact no_transition μ label kernelIn extra next D p s ⟨hp, hout, hs⟩

-- Both source and sampling labels can be typed as strictly interior points;
-- the ordered product and its full eight-dimensional values are unchanged.
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → Ball) (hK : interiorKernel ≠ 0)
    (kernelIn : S → Ball → Ball → Horizontal)
    (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal interiorKernel hK μ label octMul
      kernelIn extra next).AdmittedDomain) : ¬ D.ReproductiveBranch :=
  no_interior_branch μ label kernelIn extra next D

-- The zero measure is well posed and returns zero while arbitrary content
-- follows the specified successor. It does not return the maintained kernel.
example {S : Type*} (kernelIn : S → Horizontal → Horizontal → Horizontal)
    (extra : S → Prop) (next : S → S) (s : S) :
    (proposal (0 : Measure Unit) (fun _ => (0 : Horizontal))
      kernelIn extra next).action s = some (0, next s) := by
  simp [proposal, CarriedKernelConvolution.proposal,
    CarriedKernelConvolution.IntegrableKernel]
  funext p q
  simp [CarriedKernelConvolution.convolution]

-- A positive atomic measure also gives a defined actual output, with a
-- changing whole state, but the output is the constant octonionic unit.
example (s : Bool) :
    (proposal (Measure.dirac ()) (fun _ : Unit => (0 : Horizontal))
      (fun _ : Bool => kernel) (fun _ => True) Bool.not).action s =
        some ((fun _ _ => Drk.FPL.OctonionicCubicEndpoint.one), !s) := by
  simp [proposal, CarriedKernelConvolution.proposal,
    CarriedKernelConvolution.IntegrableKernel]
  funext p q
  simp [CarriedKernelConvolution.convolution, kernel_zero_left,
    kernel_zero_right, Drk.FPL.OctonionicCubicEndpoint.one_mul]

-- Its diagonal disagreement is at a strictly interior half-axis label.
example : (kernel (marker 0 (1/2)) (marker 0 (1/2))).1 = (64/27 : ℝ) := by
  simpa [Drk.FPL.OctonionicCubicEndpointFiniteObstruction.probe,
    Drk.FPL.OctonionicCubicEndpointFiniteObstruction.signRadius] using
    Drk.FPL.OctonionicCubicEndpointFiniteObstruction.signed_axis_pair 0 0 true true

example : (Drk.FPL.OctonionicCubicEndpoint.one : Horizontal).1 ≠ (64/27 : ℝ) := by
  norm_num [Drk.FPL.OctonionicCubicEndpoint.one]

-- The compact alternative applies to the same generic constructor. Its
-- exact return and integrability are not supplied as independent hypotheses.
example {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (label : Ω → Horizontal)
    (hK : Drk.FPL.OctonionicWeightedCubicMeasure.kernel ≠ 0)
    (kernelIn : S → Horizontal → Horizontal → Horizontal)
    (extra : S → Prop) (next : S → S)
    (D : (CarriedKernelConvolution.proposal
      Drk.FPL.OctonionicWeightedCubicMeasure.kernel hK μ label octMul
      kernelIn extra next).AdmittedDomain) (s : S) : ¬ D.admitted s :=
  compact_admitted_empty μ label kernelIn extra next D s

-- A point mass yields a well-defined compact output and advances the whole
-- state. The output is the unit kernel, so its marker diagonal disagrees
-- with the maintained compact kernel.
example (s : Bool) :
    (compactProposal (Measure.dirac ()) (fun _ : Unit => (0 : Horizontal))
      (fun _ : Bool => Drk.FPL.OctonionicWeightedCubicMeasure.kernel)
      (fun _ => True) Bool.not).action s =
        some ((fun _ _ => ((1, 0) : Horizontal)), !s) := by
  simp [compactProposal, CarriedKernelConvolution.proposal,
    CarriedKernelConvolution.IntegrableKernel]
  funext p q
  simp [CarriedKernelConvolution.convolution,
    Drk.FPL.OctonionicWeightedCubicMeasure.kernel_zero_left,
    Drk.FPL.OctonionicWeightedCubicMeasure.kernel_zero_right, octMul, gram, cross]

example : (Drk.FPL.OctonionicWeightedCubicMeasure.kernel
    Drk.FPL.OctonionicWeightedCubicMeasure.marker
    Drk.FPL.OctonionicWeightedCubicMeasure.marker).1 ≠ 1 := by
  rw [Drk.FPL.OctonionicWeightedCubicMeasure.marker_diagonal]
  norm_num

end
