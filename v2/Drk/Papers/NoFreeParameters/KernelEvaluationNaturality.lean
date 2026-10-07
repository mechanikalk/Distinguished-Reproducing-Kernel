import Drk.Papers.NoFreeParameters.SectionActionIdentification
import Drk.Papers.NoFreeParameters.KernelGeometryMeasure
import Drk.Papers.DistinguishedReproducingKernel.FixedMeasure

/-!
Formula-free naturality of evaluated kernel contractions.

The finite rule evaluates every sampled value of the input section against
K. The integral rule uses the SAME K and measure. Their covariance is proved
by expanding the contractions or changing variables, not by assuming an
intertwining identity for an unspecified successor matrix F.

Repeated finite evaluations may use different sampling data at every event.
Their actual pointwise limits are natural. The Realizes bridge connects
calculated stage formulas to the SAME proposal's actual section readouts.
The integral endpoints retain integrability and can obtain measure
preservation from the existing same-kernel metric/measure prescription.

These are evaluation operations, not a replacement whole-state datum.
No generic A.value is declared to use them. Identifying all operations of
an arbitrary reproductive construction with a natural evaluation recipe
remains a construction obligation. Raw reproduction on kernel sections is
not a proof of transverse motion or of a nonzero scalar quadratic.
-/

noncomputable section
namespace Drk.FPL.KernelEvaluationNaturality

namespace Finite
open Matrix Filter Topology
open Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport

variable {n : ℕ} {Index : Type*} [Fintype Index]

/-- Evaluate all sampled content against the unchanged canonical kernel. -/
-- Review role: SUPPORT | KernelEvaluationNaturality.Finite.evaluate
def evaluate (compact : Bool) (p : ℕ) (points : Index → Fin n → ℂ)
    (weights : Index → ℂ) (f : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  fun z => ∑ i, weights i * kernel compact p z (points i) * f (points i)

/-- Source content is evaluated at the corresponding moved point. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.pullback_at_transported_point
theorem pullback_at_transported_point (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    pullback U f (U.mulVec x) = f x := by
  change f (U.conjTranspose.mulVec (U.mulVec x)) = f x
  rw [mulVec_mulVec, hU, one_mulVec]

/-- Evaluation covariance is obtained by expanding the kernel contraction;
it is not assumed as an intertwining premise. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.evaluate_at_transported_point
theorem evaluate_at_transported_point (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (points : Index → Fin n → ℂ) (weights : Index → ℂ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    evaluate compact p (fun i => U.mulVec (points i)) weights (pullback U f)
      (U.mulVec z) = evaluate compact p points weights f z := by
  unfold evaluate
  apply Finset.sum_congr rfl
  intro i _
  rw [kernel_unitary_invariant compact p U hU,
    pullback_at_transported_point U hU]

/-- Equality of entire output sections, with every sample and all content
transported by the same unitary. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.evaluate_covariant
theorem evaluate_covariant (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (points : Index → Fin n → ℂ) (weights : Index → ℂ)
    (f : (Fin n → ℂ) → ℂ) :
    evaluate compact p (fun i => U.mulVec (points i)) weights (pullback U f) =
      pullback U (evaluate compact p points weights f) := by
  funext z
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  have h := evaluate_at_transported_point compact p U hU points weights f
    (U.conjTranspose.mulVec z)
  simpa only [mulVec_mulVec, hU', one_mulVec] using h

/-- A scalar weight rule may depend arbitrarily on the carried frame phase
and all sampled kernel comparisons. No particular coefficient formula is
chosen. These data are inputs to the evaluation, not a new datum field. -/
-- Review role: SUPPORT | KernelEvaluationNaturality.Finite.kernelWeights
def kernelWeights (compact : Bool) (p : ℕ)
    (rule : ℂ → (Index → Index → ℂ) → Index → ℂ)
    (δ : ℂ) (points : Index → Fin n → ℂ) : Index → ℂ :=
  rule δ (fun i j => kernel compact p (points i) (points j))

omit [Fintype Index] in
/-- The same carried determinant and kernel comparisons produce the same
scalar weights. Frame phase delta is not the transport determinant. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.kernelWeights_invariant
theorem kernelWeights_invariant (compact : Bool) (p : ℕ)
    (rule : ℂ → (Index → Index → ℂ) → Index → ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (δ : ℂ) (points : Index → Fin n → ℂ) :
    kernelWeights compact p rule (U.det * δ) (fun i => U.mulVec (points i)) =
      kernelWeights compact p rule δ points := by
  simp only [kernelWeights, kernel_unitary_invariant compact p U hU, hdet, one_mul]

/-- Evaluated naturality also holds when the weights are computed from the
carried phase and Gram data, with their invariance derived rather than assumed. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.evaluate_kernel_weights_covariant
theorem evaluate_kernel_weights_covariant (compact : Bool) (p : ℕ)
    (rule : ℂ → (Index → Index → ℂ) → Index → ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hdet : U.det = 1) (δ : ℂ) (points : Index → Fin n → ℂ)
    (f : (Fin n → ℂ) → ℂ) :
    evaluate compact p (fun i => U.mulVec (points i))
        (kernelWeights compact p rule (U.det * δ) (fun i => U.mulVec (points i)))
        (pullback U f) =
      pullback U (evaluate compact p points (kernelWeights compact p rule δ points) f) := by
  rw [kernelWeights_invariant compact p rule U hU hdet]
  exact evaluate_covariant compact p U hU points _ f

/-- Repeated evaluation feeds the produced section into the next contraction.
The sampling points and weights may change at every recursive event. -/
-- Review role: SUPPORT | KernelEvaluationNaturality.Finite.stage
def stage (compact : Bool) (p : ℕ) (points : ℕ → Index → Fin n → ℂ)
    (weights : ℕ → Index → ℂ) : ℕ → (((Fin n → ℂ) → ℂ) → ((Fin n → ℂ) → ℂ))
  | 0 => id
  | r + 1 => fun f => evaluate compact p (points r) (weights r)
      (stage compact p points weights r f)

/-- Every finite recursive history inherits the calculated covariance, with
its entire event-by-event sampling schedule transported. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.stage_covariant
theorem stage_covariant (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (points : ℕ → Index → Fin n → ℂ) (weights : ℕ → Index → ℂ)
    (r : ℕ) (f : (Fin n → ℂ) → ℂ) :
    stage compact p (fun k i => U.mulVec (points k i)) weights r (pullback U f) =
      pullback U (stage compact p points weights r f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [stage, ih]
    exact evaluate_covariant compact p U hU (points r) (weights r) _

/-- Sampling schedules and depth may vary with the approximation index.
Pointwise convergence of both evaluated families determines the transported
limit; no global continuity of a parameterized solution is used. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.limits_covariant
theorem limits_covariant {J : Type*} (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (points : J → ℕ → Index → Fin n → ℂ) (weights : J → ℕ → Index → ℂ)
    (depth : J → ℕ) (f source moved : (Fin n → ℂ) → ℂ)
    (l : Filter J) [NeBot l]
    (hsource : Tendsto
      (fun j => stage compact p (points j) (weights j) (depth j) f) l (𝓝 source))
    (hmoved : Tendsto
      (fun j => stage compact p (fun k i => U.mulVec (points j k i)) (weights j)
        (depth j) (pullback U f)) l (𝓝 moved)) : moved = pullback U source := by
  have hlim := ((Drk.FPL.SectionActionIdentification.continuous_pullback U).tendsto source).comp hsource
  have hcalc : (fun j => stage compact p (fun k i => U.mulVec (points j k i)) (weights j)
      (depth j) (pullback U f)) =
      fun j => pullback U (stage compact p (points j) (weights j) (depth j) f) := by
    funext j
    exact stage_covariant compact p U hU (points j) (weights j) (depth j) f
  rw [hcalc] at hmoved
  exact tendsto_nhds_unique hmoved hlim

/-- A fixed whole sampling schedule and section have fixed evaluated output.
Fixing only an anchor is not substituted for these complete-data identities. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.fixed_input_fixed_output
theorem fixed_input_fixed_output (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (points : ℕ → Index → Fin n → ℂ) (weights : ℕ → Index → ℂ)
    (f : (Fin n → ℂ) → ℂ)
    (hpoints : ∀ k i, U.mulVec (points k i) = points k i) (hf : pullback U f = f)
    (r : ℕ) : pullback U (stage compact p points weights r f) =
      stage compact p points weights r f := by
  have h := stage_covariant compact p U hU points weights r f
  have hp : (fun k i => U.mulVec (points k i)) = points := funext (fun k => funext (hpoints k))
  simpa only [hp, hf] using h.symm

/-- Calculated recursive presentation values force covariance of the SAME
realized proposal's actual output readouts. The actual stage formulas are
explicit construction calculations; desired output covariance is not a premise.
Both source and moved presentations are already allowed by A. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.actual_readout_covariant
theorem actual_readout_covariant {Kernel State J : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]
    (A : Drk.DRK.Analytic.Presentations State (Kernel × State) J)
    (l : Filter J) [NeBot l] (P : Drk.DRK.ClosureProposal Kernel State)
    (hreal : Drk.DRK.Analytic.Realizes A l P)
    {s movedState : State} {output movedOutput : Kernel × State}
    (hout : P.action s = some output) (hmoved : P.action movedState = some movedOutput)
    (readout : Kernel × State → ((Fin n → ℂ) → ℂ)) (hreadout : Continuous readout)
    (sourcePresentation : A.presentation s) (movedPresentation : A.presentation movedState)
    (compact : Bool) (p : ℕ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (points : J → ℕ → Index → Fin n → ℂ) (weights : J → ℕ → Index → ℂ)
    (depth : J → ℕ) (f : (Fin n → ℂ) → ℂ)
    (hsourceCalc : ∀ᶠ j in l, readout (A.value s sourcePresentation j) =
      stage compact p (points j) (weights j) (depth j) f)
    (hmovedCalc : ∀ᶠ j in l, readout (A.value movedState movedPresentation j) =
      stage compact p (fun k i => U.mulVec (points j k i)) (weights j)
        (depth j) (pullback U f)) :
    readout movedOutput = pullback U (readout output) := by
  have hs := (hreadout.tendsto output).comp ((hreal s output).mp hout sourcePresentation)
  have ht := (hreadout.tendsto movedOutput).comp
    ((hreal movedState movedOutput).mp hmoved movedPresentation)
  exact limits_covariant compact p U hU points weights depth f
    (readout output) (readout movedOutput) l (hs.congr' hsourceCalc) (ht.congr' hmovedCalc)

/-- Finite interior section probes recover the relation between two unknown
represented label actions from the calculated evaluation limits. Neither an
explicit formula for F or G nor their intertwining is a premise. The limits
must actually represent those actions on all coordinate probes. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Finite.label_actions_intertwine_of_limits
theorem label_actions_intertwine_of_limits {J : Type*}
    (compact : Bool) (p : ℕ) (hp : p ≠ 0)
    (F G U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (r : ℂ) (hr : r ≠ 0)
    (points : Fin n → J → ℕ → Index → Fin n → ℂ)
    (weights : Fin n → J → ℕ → Index → ℂ) (depth : Fin n → J → ℕ)
    (f : Fin n → ((Fin n → ℂ) → ℂ)) (l : Filter J) [NeBot l]
    (hsource : ∀ a, Tendsto
      (fun j => stage compact p (points a j) (weights a j) (depth a j) (f a)) l
      (𝓝 (pullback F (kernelSection compact p (Pi.single a r)))))
    (hmoved : ∀ a, Tendsto
      (fun j => stage compact p (fun k i => U.mulVec (points a j k i))
        (weights a j) (depth a j) (pullback U (f a))) l
      (𝓝 (pullback G (pullback U (kernelSection compact p (Pi.single a r)))))) :
    G * U = U * F := by
  apply (SectionActionIdentification.intertwining_iff_coordinate_sections
    compact p hp F G U r hr).mpr
  intro a
  exact limits_covariant compact p U hU (points a) (weights a) (depth a) (f a)
    _ _ l (hsource a) (hmoved a)

end Finite

namespace Integral

open MeasureTheory Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The raw integral evaluation against the maintained kernel and fixed measure. -/
-- Review role: SUPPORT | KernelEvaluationNaturality.Integral.evaluate
def evaluate (μ : Measure X) (K : X → X → ℂ) (f : X → ℂ) (z : X) : ℂ :=
  ∫ x, K z x * f x ∂μ

/-- Pullback action on scalar content; its argument and evaluation point use
the same measurable geometric symmetry. -/
-- Review role: SUPPORT | KernelEvaluationNaturality.Integral.transport
def transport (U : X ≃ᵐ X) (f : X → ℂ) : X → ℂ :=
  f ∘ U.symm

/-- Change of variables proves evaluated naturality, independently of any
state-successor or matrix formula. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Integral.evaluate_natural
theorem evaluate_natural
    (μ : Measure X) (K : X → X → ℂ) (U : X ≃ᵐ X)
    (hμ : MeasurePreserving U μ μ)
    (hK : ∀ z x, K (U z) (U x) = K z x) (f : X → ℂ) (z : X) :
    evaluate μ K (transport U f) (U z) = evaluate μ K f z := by
  unfold evaluate transport
  rw [← hμ.integral_comp' (fun x => K (U z) x * (f ∘ U.symm) x)]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply, hK]

/-- The same substitution transfers integrability in both directions. No
integrability or measurability of the kernel is silently inferred. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Integral.integrable_natural_iff
theorem integrable_natural_iff
    (μ : Measure X) (K : X → X → ℂ) (U : X ≃ᵐ X)
    (hμ : MeasurePreserving U μ μ)
    (hK : ∀ z x, K (U z) (U x) = K z x) (f : X → ℂ) (z : X) :
    Integrable (fun x => K (U z) x * transport U f x) μ ↔
      Integrable (fun x => K z x * f x) μ := by
  have he := hμ.integrable_comp_emb U.measurableEmbedding
    (g := fun x => K (U z) x * transport U f x)
  simpa only [transport, Function.comp_def, MeasurableEquiv.symm_apply_apply, hK]
    using he.symm

/-- Naturality with genuine integrability retained on both sides. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Integral.evaluate_natural_wellposed
theorem evaluate_natural_wellposed
    (μ : Measure X) (K : X → X → ℂ) (U : X ≃ᵐ X)
    (hμ : MeasurePreserving U μ μ)
    (hK : ∀ z x, K (U z) (U x) = K z x) (f : X → ℂ) (z : X)
    (hf : Integrable (fun x => K z x * f x) μ) :
    Integrable (fun x => K (U z) x * transport U f x) μ ∧
      evaluate μ K (transport U f) (U z) = evaluate μ K f z :=
  ⟨(integrable_natural_iff μ K U hμ hK f z).2 hf,
    evaluate_natural μ K U hμ hK f z⟩

/-- Exact function-level commutation is calculated from the integral. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Integral.evaluate_transport
theorem evaluate_transport
    (μ : Measure X) (K : X → X → ℂ) (U : X ≃ᵐ X)
    (hμ : MeasurePreserving U μ μ)
    (hK : ∀ z x, K (U z) (U x) = K z x) (f : X → ℂ) :
    evaluate μ K (transport U f) = transport U (evaluate μ K f) := by
  funext z
  simpa only [transport, Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    using evaluate_natural μ K U hμ hK f (U.symm z)

/-- The same calculated covariance persists at every iterate of this raw
rule. This does not identify an unspecified whole-state rule with evaluate. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Integral.iterate_evaluate_transport
theorem iterate_evaluate_transport
    (μ : Measure X) (K : X → X → ℂ) (U : X ≃ᵐ X)
    (hμ : MeasurePreserving U μ μ)
    (hK : ∀ z x, K (U z) (U x) = K z x) (f : X → ℂ) (r : ℕ) :
    (evaluate μ K)^[r] (transport U f) = transport U ((evaluate μ K)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, evaluate_transport μ K U hμ hK,
      Function.iterate_succ_apply']

/-- Existing fixed-measure reproduction supplies integrability when the
content is a kernel section, and the raw integral has its exact value. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Integral.evaluate_transported_section
theorem evaluate_transported_section
    (μ : Measure X) (K : X → X → ℂ)
    (hrep : Drk.DRK.FixedMeasure.ReproducesWith μ K)
    (U : X ≃ᵐ X) (hμ : MeasurePreserving U μ μ)
    (hK : ∀ z x, K (U z) (U x) = K z x) (z w : X) :
    Integrable (fun x => K (U z) x * transport U (fun x => K x w) x) μ ∧
      evaluate μ K (transport U (fun x => K x w)) (U z) = K z w := by
  obtain ⟨hi, he⟩ := evaluate_natural_wellposed μ K U hμ hK
    (fun x => K x w) z (hrep.1 z w)
  exact ⟨hi, he.trans (hrep.2 z w)⟩

section SameKernelMeasure

variable [MetricSpace X] [BorelSpace X]

/-- The existing same-kernel metric/measure theorem supplies measure
preservation for a fixed weighted Hausdorff measure. The same K appears in
the metric readout, weight, symmetry equation and evaluated integral. -/
-- Review role: BRIDGE | KernelEvaluationNaturality.Integral.evaluate_natural_for_kernel_measure
theorem evaluate_natural_for_kernel_measure
    (K : X → X → ℂ) (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hmetric : KernelGeometryCover.MetricFromKernel K readout)
    (U : X ≃ᵐ X) (hK : ∀ z x, K (U z) (U x) = K z x)
    (d : ℝ) (ρ : ℂ → ℝ≥0∞) (hweight : Measurable (fun x => ρ (K x x)))
    (f : X → ℂ) (z : X)
    (hf : Integrable (fun x => K z x * f x)
      ((Measure.hausdorffMeasure d).withDensity (fun x => ρ (K x x)))) :
    let μ := (Measure.hausdorffMeasure d).withDensity (fun x => ρ (K x x))
    Integrable (fun x => K (U z) x * transport U f x) μ ∧
      evaluate μ K (transport U f) (U z) = evaluate μ K f z := by
  exact evaluate_natural_wellposed _ K U
    (KernelGeometryMeasure.weighted_measurePreserving_of_exact_kernel
      K readout hmetric U hK U.surjective d ρ hweight) hK f z hf

end SameKernelMeasure

end Integral
end Drk.FPL.KernelEvaluationNaturality
