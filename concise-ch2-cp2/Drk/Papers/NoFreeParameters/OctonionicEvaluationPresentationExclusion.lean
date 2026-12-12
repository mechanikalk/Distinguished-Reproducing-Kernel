import Drk.Papers.NoFreeParameters.FiniteKernelPresentationCoverage
import Drk.Papers.NoFreeParameters.OctonionicOperatorKernelObstruction

/-!
Supply finite-stage positivity from actual real evaluation-adjoint kernels,
then exclude the literal octonionic endpoint as their presentation limit.
The stage vectors are the actual adjoint sections E_a*1; their Gram identity
is proved by adjointness. No stage Gram formula, invariant unit line, common
normalization, or pointwise identification with the literal kernel is assumed.

Only the unit-column scalar pairings of seventeen probes need converge.
An additional RKHS
endpoint even allows a different Hilbert carrier at each stage. The calculated
evaluation-presentation constructor retains every other output-state field;
Realizes connects it to the same actual proposal. Its literal-output exclusion
has neither hstage nor hvalues: the stage kernel is calculated and the excluded
target is the existing literal operator kernel.

This covers evaluation-generated approximations of that literal endpoint,
including actions not specified as convolution. It does not identify other
octonionic kernels, or the existing positive radial diagnostic, with the
literal endpoint. Realizes for the evaluation-generated stages remains the
actual-action connection, not a consequence of this positivity calculation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.OctonionicEvaluationPresentationExclusion

open Filter Topology Drk.DRK
open OctonionicCubicEndpointFiniteObstruction (Packet coefficient euclidean)
open OctonionicEvaluationReproduction (Ball Value ballProbe)
open scoped RealInnerProductSpace

/-- Full real operator-valued kernels on the existing strict octonionic ball. -/
-- Review role: SUPPORT | OctonionicEvaluationPresentationExclusion.Kernel
abbrev Kernel := Ball → Ball → (Value →L[ℝ] Value)

/-- The real unit is only a tested value, not a restriction of the value fiber. -/
-- Review role: SUPPORT | OctonionicEvaluationPresentationExclusion.unitReadout
def unitReadout (K : Kernel) (a b : Packet) : ℝ :=
  inner ℝ (euclidean OctonionicCubicEndpoint.one)
    (K (ballProbe a) (ballProbe b) (euclidean OctonionicCubicEndpoint.one))

/-- The existing seventeen-point coefficient packet, applied to operator kernels. -/
-- Review role: SUPPORT | OctonionicEvaluationPresentationExclusion.packetEnergy
def packetEnergy (K : Kernel) : ℝ :=
  FiniteKernelPresentationCoverage.energy coefficient (unitReadout K)

/-- Finite operator evaluation and the real unit pairing are continuous. -/
-- Review role: BRIDGE | OctonionicEvaluationPresentationExclusion.unitReadout_continuous
theorem unitReadout_continuous (a b : Packet) : Continuous (fun K => unitReadout K a b) := by
  unfold unitReadout
  fun_prop

/-- Adjointness supplies the exact finite stage Gram identity. -/
-- Review role: BRIDGE | OctonionicEvaluationPresentationExclusion.unitReadout_evaluation
theorem unitReadout_evaluation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : Ball → H →L[ℝ] Value) (a b : Packet) :
    unitReadout (EvaluationKernelReproduction.kernel E) a b =
      inner ℝ ((E (ballProbe a)).adjoint (euclidean OctonionicCubicEndpoint.one))
        ((E (ballProbe b)).adjoint (euclidean OctonionicCubicEndpoint.one)) :=
  (OctonionicEvaluationReproduction.unit_section_pairing E (ballProbe a) (ballProbe b)).symm

/-- The entire stage kernel is calculated by the existing evaluation API;
positivity is a theorem about those same adjoint sections. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.evaluation_packetEnergy_nonneg
theorem evaluation_packetEnergy_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (E : Ball → H →L[ℝ] Value) :
    0 ≤ packetEnergy (EvaluationKernelReproduction.kernel E) := by
  unfold packetEnergy FiniteKernelPresentationCoverage.energy
  simp_rw [unitReadout_evaluation]
  exact FiniteKernelPresentationCoverage.gram_energy_nonneg coefficient _

/-- Actual RKHS kernel sections independently supply the same finite positivity. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.rkhs_packetEnergy_nonneg
theorem rkhs_packetEnergy_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ball Value] :
    0 ≤ packetEnergy (RKHS.kernel H) := by
  have hpair (a b : Packet) : unitReadout (RKHS.kernel H) a b =
      inner ℝ (RKHS.kerFun H (ballProbe a) (euclidean OctonionicCubicEndpoint.one))
        (RKHS.kerFun H (ballProbe b) (euclidean OctonionicCubicEndpoint.one)) := by
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
    rfl
  unfold packetEnergy FiniteKernelPresentationCoverage.energy
  simp_rw [hpair]
  exact FiniteKernelPresentationCoverage.gram_energy_nonneg coefficient _

/-- The finite target values are computed from the literal operator action;
no independent hvalues premise is used. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.literal_packetEnergy
theorem literal_packetEnergy :
    packetEnergy OctonionicOperatorKernelObstruction.operatorKernel =
      -(11177728 / 975375 : ℝ) := by
  have hvalue (a b : Packet) :
      unitReadout OctonionicOperatorKernelObstruction.operatorKernel a b =
        (OctonionicCubicEndpoint.kernel
          (OctonionicCubicEndpointFiniteObstruction.probe a)
          (OctonionicCubicEndpointFiniteObstruction.probe b)).1 := by
    rw [unitReadout, OctonionicOperatorKernelObstruction.operatorKernel_apply,
      OctonionicCubicEndpoint.mul_one, OctonionicEvaluationReproduction.unit_pairing]
    rfl
  unfold packetEnergy FiniteKernelPresentationCoverage.energy
  simp_rw [hvalue]
  exact OctonionicCubicEndpointFiniteObstruction.negative_energy

/-- Limits of the finite scalar readouts preserve their nonnegative packet
energy. No common Gram carrier or full operator-kernel limit is required. -/
-- Review role: BRIDGE | OctonionicEvaluationPresentationExclusion.packetEnergy_nonneg_of_limits
theorem packetEnergy_nonneg_of_limits {I : Type*} (l : Filter I) [NeBot l]
    (K : I → Kernel) (target : Kernel)
    (hnonneg : ∀ᶠ j in l, 0 ≤ packetEnergy (K j))
    (hlimit : ∀ a b, Tendsto (fun j => unitReadout (K j) a b) l
      (𝓝 (unitReadout target a b))) : 0 ≤ packetEnergy target := by
  have he : Tendsto (fun j => packetEnergy (K j)) l (𝓝 (packetEnergy target)) := by
    unfold packetEnergy FiniteKernelPresentationCoverage.energy
    apply tendsto_finset_sum
    intro a _
    apply tendsto_finset_sum
    intro b _
    exact tendsto_const_nhds.mul (hlimit a b)
  exact ge_of_tendsto he hnonneg

/-- The literal packet cannot be a finite-readout limit of actual evaluation
kernels. The stage Gram formula is supplied internally by adjointness. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.no_literal_evaluation_limits
theorem no_literal_evaluation_limits {I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (l : Filter I) [NeBot l] (E : I → Ball → H →L[ℝ] Value)
    (hlimit : ∀ a b, Tendsto
      (fun j => unitReadout (EvaluationKernelReproduction.kernel (E j)) a b) l
      (𝓝 (unitReadout OctonionicOperatorKernelObstruction.operatorKernel a b))) : False := by
  have h := packetEnergy_nonneg_of_limits l
    (fun j => EvaluationKernelReproduction.kernel (E j)) _
    (Eventually.of_forall fun j => evaluation_packetEnergy_nonneg (E j)) hlimit
  rw [literal_packetEnergy] at h
  norm_num at h

/-- Even varying the RKHS and its Hilbert carrier at every stage cannot
produce the literal finite packet. Each stage uses its own actual sections. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.no_literal_rkhs_limits
theorem no_literal_rkhs_limits {I : Type*} (H : I → Type*)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, CompleteSpace (H j)] [∀ j, RKHS ℝ (H j) Ball Value]
    (l : Filter I) [NeBot l]
    (hlimit : ∀ a b, Tendsto (fun j => unitReadout (RKHS.kernel (H j)) a b) l
      (𝓝 (unitReadout OctonionicOperatorKernelObstruction.operatorKernel a b))) : False := by
  have h := packetEnergy_nonneg_of_limits l (fun j => RKHS.kernel (H j)) _
    (Eventually.of_forall fun j => rkhs_packetEnergy_nonneg (H := H j)) hlimit
  rw [literal_packetEnergy] at h
  norm_num at h

/-- Form the actual operator-kernel component of each evaluation-stage output.
Every other output-state field and every allowed presentation is retained. -/
-- Review role: SUPPORT | OctonionicEvaluationPresentationExclusion.evaluationPresentations
def evaluationPresentations {S I H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I) :
    Analytic.Presentations S (Kernel × S) I where
  presentation := A.presentation
  nonempty := A.nonempty
  value s p j := (EvaluationKernelReproduction.kernel (A.value s p j).1, (A.value s p j).2)

/-- Any actual output of these realized evaluation-generated presentations
has nonnegative finite energy. No stage identification is supplied. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.actual_output_packetEnergy_nonneg
theorem actual_output_packetEnergy_nonneg {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ClosureProposal Kernel S)
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    {s t : S} {K : Kernel} (hout : P.action s = some (K, t)) :
    0 ≤ packetEnergy K := by
  obtain ⟨p⟩ := A.nonempty s
  apply packetEnergy_nonneg_of_limits l
    (fun j => EvaluationKernelReproduction.kernel (A.value s p j).1) K
    (Eventually.of_forall fun j => evaluation_packetEnergy_nonneg (A.value s p j).1)
  intro a b
  have hval : Tendsto ((evaluationPresentations A).value s p) l (𝓝 (K, t)) :=
    ((hreal s (K, t)).mp hout) p
  have hfst : Tendsto (fun j => ((evaluationPresentations A).value s p j).1) l (𝓝 K) :=
    (continuous_fst.tendsto (K, t)).comp hval
  exact ((unitReadout_continuous a b).tendsto K).comp hfst

/-- A direct exclusion of the literal actual output: both the stage Gram
and the target packet values are calculated, eliminating hstage and hvalues. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.no_literal_output
theorem no_literal_output {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ClosureProposal Kernel S)
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    (s t : S) :
    P.action s ≠ some (OctonionicOperatorKernelObstruction.operatorKernel, t) := by
  intro hout
  have h := actual_output_packetEnergy_nonneg P A l hreal hout
  rw [literal_packetEnergy] at h
  norm_num at h

/-- Admission's actual predecessor forces a necessary inequality on the
maintained kernel itself. No formula for that kernel or for the proposal's
whole-state action is supplied. The evaluations' adjointness already gives
the nonnegative stage energies used by the actual-output theorem. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.admitted_packetEnergy_nonneg
theorem admitted_packetEnergy_nonneg {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ClosureProposal Kernel S) (D : P.AdmittedDomain)
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    {s : S} (hs : D.admitted s) : 0 ≤ packetEnergy P.kernel := by
  obtain ⟨p, _, hout⟩ := D.prior hs
  exact actual_output_packetEnergy_nonneg P A l hreal hout

/-- The calculated negative packet conflicts with the generic maintained-
kernel inequality. No forward-branch or action-form premise is needed. -/
-- Review role: MAIN | OctonionicEvaluationPresentationExclusion.admitted_kernel_ne_literal
theorem admitted_kernel_ne_literal {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ClosureProposal Kernel S) (D : P.AdmittedDomain)
    (A : Analytic.Presentations S ((Ball → H →L[ℝ] Value) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes (evaluationPresentations A) l P)
    {s : S} (hs : D.admitted s) :
    P.kernel ≠ OctonionicOperatorKernelObstruction.operatorKernel := by
  intro hkernel
  have hnonneg := admitted_packetEnergy_nonneg P D A l hreal hs
  rw [hkernel, literal_packetEnergy] at hnonneg
  norm_num at hnonneg

end Drk.FPL.OctonionicEvaluationPresentationExclusion
