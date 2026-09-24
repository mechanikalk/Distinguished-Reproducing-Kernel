import Drk.Papers.Common
import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Drk.Papers.DistinguishedReproducingKernel.KernelTransport
import Drk.Papers.DistinguishedReproducingKernel.PhaseResponse
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
The response of the SAME partial whole-state action, in a real normed chart.
It is computed from its produced-state component, not supplied as another map.
The arbitrary zero outside the technical domain is irrelevant whenever the
action has a local realized chart; germ-independence is proved below.

This does not assert that every DRK realization has such a differentiable chart,
that chart norms are the maintained metric, or that the output lies in a single
primitive channel. Those are construction obligations, not structure fields
silently asserting C5–C7.
-/

noncomputable section
namespace Drk.DRK.WholeStateResponse

open Filter Topology
open scoped Drk.RealScalars

variable {Kernel E : Type*} [Zero Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Totalization used only locally where the original action has a value. -/
def producedState (P : ClosureProposal Kernel E) (s : E) : E :=
  ((P.action s).map Prod.snd).getD 0

/-- The first response is determined by the actual produced-state action.
Every interpretation as a derivative requires differentiability, since mathlib
uses zero as the default `fderiv` at a nondifferentiable point. -/
def response (P : ClosureProposal Kernel E) (s : E) : E →L[ℝ] E :=
  fderiv ℝ (producedState P) s

omit [NormedSpace ℝ E] in
theorem producedState_of_output (P : ClosureProposal Kernel E) {s t : E} {k : Kernel}
    (hout : P.action s = some (k, t)) : producedState P s = t := by
  simp [producedState, hout]

omit [NormedSpace ℝ E] in
theorem producedState_of_transition {P : ClosureProposal Kernel E}
    (D : P.AdmittedDomain) {s t : E} (h : D.Transition s t) : producedState P s = t :=
  producedState_of_output P h.2.1

/-- Any locally realized content formula computes the same action-derived response. -/
theorem response_eq_of_local_action (P : ClosureProposal Kernel E) {s : E} {f : E → E}
    (hact : ∀ᶠ x in 𝓝 s, P.action x = some (P.kernel, f x)) :
    response P s = fderiv ℝ f s := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hact] with x hx
  exact producedState_of_output P hx

/-- Differentiability is transported from the local formula to the actual action. -/
theorem hasResponse_of_local_action (P : ClosureProposal Kernel E) {s : E} {f : E → E}
    {T : E →L[ℝ] E} (hact : ∀ᶠ x in 𝓝 s, P.action x = some (P.kernel, f x))
    (hf : HasFDerivAt f T s) : HasFDerivAt (producedState P) T s := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [hact] with x hx
  exact producedState_of_output P hx

/-- This rules out choosing a different response after the whole-state action is fixed. -/
theorem response_unique (P : ClosureProposal Kernel E) {s : E} {T : E →L[ℝ] E}
    (hT : HasFDerivAt (producedState P) T s) : response P s = T := hT.fderiv

/-- Existing C4 analytic realization identifies a local limit formula with this response. -/
theorem response_eq_of_stable_presentations {I : Type*}
    [TopologicalSpace (Kernel × E)] (A : Analytic.Presentations E (Kernel × E) I)
    (l : Filter I) (P : ClosureProposal Kernel E) (hreal : Analytic.Realizes A l P)
    {s : E} {f : E → E}
    (hstable : ∀ᶠ x in 𝓝 s, A.StableAt l x (P.kernel, f x)) :
    response P s = fderiv ℝ f s := by
  apply response_eq_of_local_action P
  filter_upwards [hstable] with x hx
  exact (hreal x (P.kernel, f x)).mpr hx

section KernelChart

variable [NormedAddCommGroup Kernel] [NormedSpace ℝ Kernel]

def realizedPair (P : ClosureProposal Kernel E) (s : E) : Kernel × E :=
  (P.action s).getD (0, 0)

/-- On a chart with exact K return, the pair derivative has zero kernel component
and retains the whole produced-state derivative. -/
theorem pair_response (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (producedState P) s)
    (hreturn : ∀ᶠ x in 𝓝 s, ∃ t, P.action x = some (P.kernel, t)) :
    HasFDerivAt (realizedPair P)
      ((0 : E →L[ℝ] Kernel).prod (response P s)) s := by
  apply ((hasFDerivAt_const P.kernel s).prodMk hdiff.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [hreturn] with x hx
  obtain ⟨t, ht⟩ := hx
  simp [realizedPair, producedState, ht]

/-- C1's reproductive branch supplies exact local pair return on an open admitted chart. -/
theorem pair_response_of_branch (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : E} (hopen : ∀ᶠ x in 𝓝 s, D.admitted x)
    (hdiff : DifferentiableAt ℝ (producedState P) s) :
    HasFDerivAt (realizedPair P)
      ((0 : E →L[ℝ] Kernel).prod (response P s)) s := by
  apply pair_response P hdiff
  filter_upwards [hopen] with x hx
  obtain ⟨t, ht⟩ := B.continues hx
  exact ⟨t, ht.2.1⟩

end KernelChart

section Metric

/-- A local distance-preserving update has a norm-preserving derivative. The
metric premise is about the actual nonlinear map, not an assumed derivative. -/
theorem derivative_norm_of_local_distance {f : E → E} {s : E} {T : E →L[ℝ] E}
    (hf : HasFDerivAt f T s)
    (hmetric : ∀ᶠ x in 𝓝 s, ‖f x - f s‖ = ‖x - s‖) (v : E) : ‖T v‖ = ‖v‖ := by
  have hline : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s
  have hcurve : HasDerivAt (fun t : ℝ => f (s + t • v)) (T v) 0 := by
    have hf' : HasFDerivAt f T (s + (0 : ℝ) • v) := by simpa using hf
    exact hf'.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ => s + t • v) (𝓝 (0 : ℝ)) (𝓝 s) := by
    simpa using hline.continuousAt.tendsto
  have hnorm : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖slope (fun r : ℝ => f (s + r • v)) 0 t‖ = ‖v‖ := by
    filter_upwards [(htend.eventually hmetric).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hne
    have ht0 : t ≠ 0 := hne
    rw [slope_def_module]
    simp only [sub_zero, zero_smul, add_zero, norm_smul, ht, add_sub_cancel_left]
    rw [norm_inv, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht0),
      one_mul]
  have heq : (fun t : ℝ => ‖slope (fun r : ℝ => f (s + r • v)) 0 t‖)
      =ᶠ[𝓝[≠] 0] (fun _ => ‖v‖) := hnorm
  have hc : Tendsto (fun t : ℝ => ‖slope (fun r : ℝ => f (s + r • v)) 0 t‖)
      (𝓝[≠] 0) (𝓝 ‖v‖) := tendsto_const_nhds.congr' heq.symm
  exact tendsto_nhds_unique hcurve.tendsto_slope.norm hc

theorem response_norm_preserved (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (producedState P) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖producedState P x - producedState P s‖ = ‖x - s‖) (v : E) :
    ‖response P s v‖ = ‖v‖ :=
  derivative_norm_of_local_distance hdiff.hasFDerivAt hmetric v

/-- The maintained positive chart metric prevents loss of an actual first response. -/
theorem response_injective (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (producedState P) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖producedState P x - producedState P s‖ = ‖x - s‖) :
    Function.Injective (response P s) := by
  intro v w hvw
  have h := response_norm_preserved P hdiff hmetric (v - w)
  rw [map_sub, hvw, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

end Metric

section GramAction

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The kernel calculated from the SAME transport as the produced-state update. -/
def gramReturn (T : H →L[ℂ] H) (z w : X) : ℂ :=
  inner ℂ (T (RKHS.kerFun H z 1)) (T (RKHS.kerFun H w 1))

/-- For this specified joint action formula, exact kernel return follows from
the actual reproductive transition. It is not another supplied Gram identity. -/
theorem gram_return_of_transition
    (P : ClosureProposal (X → X → ℂ) H) (D : P.AdmittedDomain)
    (hmaintained : P.kernel = fun z w => RKHS.kernel H z w 1)
    (T : H →L[ℂ] H) {s t : H}
    (hact : P.action s = some (gramReturn T, T s)) (htransition : D.Transition s t) :
    KernelTransport.ReturnsKernel T := by
  have hk : gramReturn T = P.kernel :=
    congrArg Prod.fst (Option.some.inj (hact.symm.trans htransition.2.1))
  intro z w
  change gramReturn T z w = _
  rw [hk, hmaintained]

/-- The response of the partial whole-state action is now identified with its
calculated transport, rather than supplied independently. C3 must still justify
this action formula and its state interpretation for the intended realization. -/
theorem response_of_gram_action
    (P : ClosureProposal (X → X → ℂ) H) (D : P.AdmittedDomain)
    (T : H →L[ℂ] H) {s t : H}
    (hact : ∀ᶠ x in 𝓝 s, P.action x = some (gramReturn T, T x))
    (htransition : D.Transition s t) : response P s = T.restrictScalars ℝ := by
  have hk : gramReturn T = P.kernel :=
    congrArg Prod.fst (Option.some.inj (hact.self_of_nhds.symm.trans htransition.2.1))
  apply response_unique
  apply hasResponse_of_local_action P (f := fun x => T x)
  · filter_upwards [hact] with x hx
    simpa only [hk] using hx
  · exact (T.restrictScalars ℝ).hasFDerivAt

/-- C1/C2 and the common action formula force preservation of the computed
response norm. No separate norm/isometry assumption about that response is used. -/
theorem response_metric_of_gram_action
    (P : ClosureProposal (X → X → ℂ) H) (D : P.AdmittedDomain)
    (hmaintained : P.kernel = fun z w => RKHS.kernel H z w 1)
    (T : H →L[ℂ] H) {s t : H}
    (hact : ∀ᶠ x in 𝓝 s, P.action x = some (gramReturn T, T x))
    (htransition : D.Transition s t) (v : H) : ‖response P s v‖ = ‖v‖ := by
  rw [response_of_gram_action P D T hact htransition]
  exact KernelTransport.norm_preserved T
    (gram_return_of_transition P D hmaintained T hact.self_of_nhds htransition) v

/-- In this section-state chart the actual response retains the nonzero phase
tangent at a nonzero state. Admission of that phase curve and boundary/horizontal
identification are separate; a nonzero kernel does not declare all variations admitted. -/
theorem phase_survives_gram_action
    (P : ClosureProposal (X → X → ℂ) H) (D : P.AdmittedDomain)
    (hmaintained : P.kernel = fun z w => RKHS.kernel H z w 1)
    (T : H →L[ℂ] H) {s t : H} (hs : s ≠ 0)
    (hact : ∀ᶠ x in 𝓝 s, P.action x = some (gramReturn T, T x))
    (htransition : D.Transition s t) : response P s (Complex.I • s) ≠ 0 := by
  intro hzero
  have hn := response_metric_of_gram_action P D hmaintained T hact htransition
    (Complex.I • s)
  rw [hzero, norm_zero] at hn
  exact PhaseResponse.tangent_ne_zero hs (norm_eq_zero.mp hn.symm)

end GramAction

end Drk.DRK.WholeStateResponse
