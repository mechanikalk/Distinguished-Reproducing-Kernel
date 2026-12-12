import Drk.Papers.NoFreeParameters.GeneratedScalarCommutant
import Drk.Papers.NoFreeParameters.ActualPresentationNaturality

/-!
Transfer SAME-input evaluated presentation identities to the commutant of the
actual generator, over a real normed associative algebra. No complex matrix
carrier or closed formula for the actual flow is assumed.

Covariance between different inputs does not supply the displayed fixed-input
stage identity. Likewise, convergence alone does not manufacture it. The
derivative is taken after the actual output has been identified by its limits.
-/

noncomputable section
namespace Drk.FPL.GeneratedScalarFlow

open Filter Topology Drk.DRK

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Symmetry of the same actual flow differentiates to generator commutation. -/
-- Review role: BRIDGE | GeneratedScalarFlow.commute_of_flow_identity
theorem commute_of_flow_identity (U : ℝ → A) (Q a : A)
    (hderiv : HasDerivAt U Q 0)
    (hfixed : ∀ᶠ t in 𝓝 (0 : ℝ), a * U t = U t * a) : Commute a Q := by
  exact (hderiv.const_mul a).unique
    ((hderiv.mul_const a).congr_of_eventuallyEq hfixed)

/-- Even local commutation with the Euler flow is equivalent to commutation
with its generator. This is not inferred from preservation of a metric. -/
-- Review role: BRIDGE | GeneratedScalarFlow.commute_exp_iff_generator
theorem commute_exp_iff_generator [CompleteSpace A] (Q a : A) :
    (∀ᶠ t in 𝓝 (0 : ℝ), Commute a (NormedSpace.exp (t • Q))) ↔ Commute a Q := by
  constructor
  · intro h
    apply commute_of_flow_identity (fun t : ℝ => NormedSpace.exp (t • Q)) Q a
    · simpa using hasDerivAt_exp_smul_const Q (0 : ℝ)
    · exact h
  · intro h
    exact Filter.Eventually.of_forall (fun t => (h.smul_right t).exp_right)

section Presentations

variable {Kernel State I : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]

omit [NormedAlgebra ℝ A] in
/-- Two allowed presentations of the SAME source transfer a calculated
commutation identity to the actual readout. -/
-- Review role: BRIDGE | GeneratedScalarFlow.readout_commute_of_actual_presentations
theorem readout_commute_of_actual_presentations
    (B : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes B l P)
    {s : State} {output : Kernel × State} (hout : P.action s = some output)
    (readout : Kernel × State → A) (hr : Continuous readout)
    (a : A) (p q : B.presentation s)
    (hstage : ∀ᶠ j in l,
      a * readout (B.value s p j) = readout (B.value s q j) * a) :
    Commute a (readout output) := by
  have hlim := (hreal s output).mp hout
  have hp : Tendsto (fun j => a * readout (B.value s p j)) l
      (𝓝 (a * readout output)) :=
    tendsto_const_nhds.mul (hr.tendsto output |>.comp (hlim p))
  have hq : Tendsto (fun j => readout (B.value s q j) * a) l
      (𝓝 (readout output * a)) :=
    (hr.tendsto output |>.comp (hlim q)).mul tendsto_const_nhds
  exact tendsto_nhds_unique hp (hq.congr' (Filter.EventuallyEq.symm hstage))

/-- Presentation transport gives symmetry of the actual output before its
derivative is taken; no differentiation through a limit is used. -/
-- Review role: BRIDGE | GeneratedScalarFlow.generator_commute_of_actual_presentations
theorem generator_commute_of_actual_presentations
    (B : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes B l P)
    (source : ℝ → State) (output : ℝ → Kernel × State)
    (hout : ∀ᶠ t in 𝓝 (0 : ℝ), P.action (source t) = some (output t))
    (readout : Kernel × State → A) (hr : Continuous readout)
    (Q a : A) (hderiv : HasDerivAt (fun t => readout (output t)) Q 0)
    (hstage : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p q : B.presentation (source t),
      ∀ᶠ j in l, a * readout (B.value (source t) p j) =
        readout (B.value (source t) q j) * a) : Commute a Q := by
  apply commute_of_flow_identity (fun t => readout (output t)) Q a hderiv
  filter_upwards [hout, hstage] with t ht hs
  obtain ⟨p, q, hpq⟩ := hs
  exact readout_commute_of_actual_presentations B l P hreal ht readout hr a p q hpq

/-- A complete conditional supplier connection: same-input evaluated
transport gives the scalar commutant; generated-response C7 and faithfulness
then identify the ambient scalar algebra with the already generated complex
field. The stage identities must cover every scalar in THIS algebra. -/
-- Review role: MAIN | GeneratedScalarFlow.ambientComplexEquivOfActualPresentations
def ambientComplexEquivOfActualPresentations [Nontrivial A]
    {E : Type*} [AddCommGroup E] [Module A E] [FaithfulSMul A E]
    (B : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes B l P)
    (source : ℝ → State) (output : ℝ → Kernel × State)
    (hout : ∀ᶠ t in 𝓝 (0 : ℝ), P.action (source t) = some (output t))
    (readout : Kernel × State → A) (hr : Continuous readout)
    (Q : A) (hderiv : HasDerivAt (fun t => readout (output t)) Q 0)
    {w : ℝ} (hw : 0 < w) (hquad : Q * Q = (-(w ^ 2)) • (1 : A)) (u : E)
    (hC7 : letI := C7Euler.complexAction (E := E) Q hw hquad
      (C7Euler.generatedResponse Q hw hquad u).C7)
    (hstage : ∀ a : A, ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p q : B.presentation (source t),
      ∀ᶠ j in l, a * readout (B.value (source t) p j) =
        readout (B.value (source t) q j) * a) : A ≃ₐ[ℝ] ℂ :=
  GeneratedScalarCommutant.ambientComplexEquivOfC7 Q hw hquad u hC7
    (fun a => generator_commute_of_actual_presentations B l P hreal
      source output hout readout hr Q a hderiv (hstage a))

end Presentations

/-- The existing reproductive construction supplies commutation for a
unitary transport fixing its COMPLETE input. This does not quantify over
arbitrary ambient scalar actions or merely origin-fixing transports. -/
-- Review role: BRIDGE | GeneratedScalarFlow.actual_generator_commute_of_fixed_state
theorem actual_generator_commute_of_fixed_state {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : GlobalReturnSuccessor.State compact Index}
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (hfix : ActualSuccessorCovariance.transportState compact Index U s = s) :
    Commute U (GlobalReturnSuccessor.stateGenerator s) := by
  have h := ActualPresentationNaturality.stateGenerator_transport U hU hs
  rw [hfix] at h
  have hm := congrArg (fun M => M * U) h
  simpa only [Matrix.mul_assoc, hU, Matrix.mul_one] using hm.symm

end Drk.FPL.GeneratedScalarFlow
