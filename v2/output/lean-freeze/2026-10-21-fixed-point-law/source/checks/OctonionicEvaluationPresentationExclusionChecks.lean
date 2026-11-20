import Drk.Papers.NoFreeParameters.OctonionicEvaluationPresentationExclusion
import Drk.Papers.NoFreeParameters.OctonionicRadialEvaluationAudit

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology Drk.DRK Drk.FPL
open OctonionicCubicEndpointFiniteObstruction (Packet coefficient euclidean probe)
open OctonionicEvaluationReproduction (Ball Value ballProbe)
open OctonionicEvaluationPresentationExclusion

-- Positivity is read from actual adjoint sections without prescribing the
-- unit line as an invariant value space or assuming a stage Gram identity.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : Ball → H →L[ℝ] Value) :
    0 ≤ packetEnergy (EvaluationKernelReproduction.kernel E) :=
  evaluation_packetEnergy_nonneg E

-- Native left operators themselves are valid real evaluation maps. Their
-- actual adjoint-composition kernel has nonnegative energy on this same
-- seventeen-probe packet, despite the native coefficient associator.
example : 0 ≤ packetEnergy (EvaluationKernelReproduction.kernel
    (fun p : Ball => OctonionicOperatorKernelObstruction.leftOperator p.val)) :=
  evaluation_packetEnergy_nonneg _

-- Only finite real readings converge; no operator, vector or full-kernel
-- convergence is required, and the RKHS carrier may vary with the stage.
example {I : Type*} (H : I → Type*)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, CompleteSpace (H j)] [∀ j, RKHS ℝ (H j) Ball Value]
    (l : Filter I) [NeBot l]
    (hlimit : ∀ a b, Tendsto (fun j => unitReadout (RKHS.kernel (H j)) a b) l
      (𝓝 (unitReadout OctonionicOperatorKernelObstruction.operatorKernel a b))) : False :=
  no_literal_rkhs_limits H l hlimit

-- The presentation constructor calculates its kernel component and retains
-- the literal remaining state component. No stage-output identity is assumed.
example {S I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I)
    (s : S) (p : A.presentation s) (j : I) :
    ((evaluationPresentations A).value s p j).1 =
        EvaluationKernelReproduction.kernel (A.value s p j).1 ∧
      ((evaluationPresentations A).value s p j).2 = (A.value s p j).2 := ⟨rfl, rfl⟩

-- The endpoint concerns the same actual action and an explicitly excluded
-- output. Neither a maintained-kernel equality nor hstage/hvalues is supplied.
example {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ClosureProposal Kernel S)
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    (s t : S) : P.action s ≠ some (OctonionicOperatorKernelObstruction.operatorKernel, t) :=
  no_literal_output P A l hreal s t

-- The same route first derives a necessary inequality for any maintained
-- kernel, before any octonionic target values are inserted.
example {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ClosureProposal Kernel S) (D : P.AdmittedDomain)
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    {s : S} (hs : D.admitted s) : 0 ≤ packetEnergy P.kernel :=
  admitted_packetEnergy_nonneg P D A l hreal hs

-- Prior production suffices to reject admission when the maintained kernel
-- is the literal candidate; no forward branch or convolution formula occurs.
example {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ClosureProposal Kernel S) (D : P.AdmittedDomain)
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    (hkernel : P.kernel = OctonionicOperatorKernelObstruction.operatorKernel)
    (s : S) : ¬ D.admitted s := fun hs =>
  admitted_kernel_ne_literal P D A l hreal hs hkernel

-- The existing positive radial feature control supplies positivity, but its
-- actual packet energy is zero. It is not silently identified with the
-- distinct negative-energy literal target.
example : packetEnergy (fun p q : Ball =>
    OctonionicRadialEvaluationAudit.operatorKernel p.val q.val) = 0 := by
  have hvalue (a b : Packet) :
      unitReadout (fun p q : Ball =>
        OctonionicRadialEvaluationAudit.operatorKernel p.val q.val) a b =
      OctonionicRadialEvaluationAudit.scalarKernel (probe a) (probe b) := by
    change inner ℝ (euclidean OctonionicCubicEndpoint.one)
      (OctonionicRadialEvaluationAudit.evaluation (probe a)
        ((OctonionicRadialEvaluationAudit.evaluation (probe b)).adjoint
          (euclidean OctonionicCubicEndpoint.one))) = _
    rw [OctonionicRadialEvaluationAudit.evaluation_contraction,
      real_inner_smul_right, OctonionicEvaluationReproduction.unit_pairing]
    simp [OctonionicCubicEndpoint.one]
  unfold packetEnergy FiniteKernelPresentationCoverage.energy
  simp_rw [hvalue]
  exact OctonionicRadialEvaluationAudit.packet_energy_zero

#print axioms unitReadout_continuous
#print axioms unitReadout_evaluation
#print axioms evaluation_packetEnergy_nonneg
#print axioms rkhs_packetEnergy_nonneg
#print axioms literal_packetEnergy
#print axioms packetEnergy_nonneg_of_limits
#print axioms no_literal_evaluation_limits
#print axioms no_literal_rkhs_limits
#print axioms actual_output_packetEnergy_nonneg
#print axioms no_literal_output
#print axioms admitted_packetEnergy_nonneg
#print axioms admitted_kernel_ne_literal
