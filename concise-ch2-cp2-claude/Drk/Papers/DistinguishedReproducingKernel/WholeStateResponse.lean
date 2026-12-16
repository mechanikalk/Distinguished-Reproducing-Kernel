-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.KernelRealization
import Drk.Papers.DistinguishedReproducingKernel.KernelTransport
import Drk.Papers.DistinguishedReproducingKernel.PhaseResponse
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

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

variable {Kernel E : Type*} [Zero Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first response is determined by the actual produced-state action.
Every interpretation as a derivative requires differentiability, since mathlib
uses zero as the default `fderiv` at a nondifferentiable point. -/
-- Review role: SUPPORT | WholeStateResponse.response
def response (P : ClosureProposal Kernel E) (s : E) : E →L[ℝ] E :=
  fderiv ℝ (P.successor) s

/-- The full image of admitted first variations; no rank is assigned to it. -/
-- Review role: SUPPORT | WholeStateResponse.responseSpace
def responseSpace (P : ClosureProposal Kernel E) (s : E) (A : Submodule ℝ E) :
    Submodule ℝ E := A.map (response P s).toLinearMap

/-- Any locally realized content formula computes the same action-derived response. -/
-- Review role: BRIDGE | WholeStateResponse.response_eq_of_local_action
theorem response_eq_of_local_action (P : ClosureProposal Kernel E) {s : E} {f : E → E}
    (hact : ∀ᶠ x in 𝓝 s, P.action x = some (P.kernel, f x)) :
    response P s = fderiv ℝ f s := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hact] with x hx
  exact P.successor_of_output hx

/-- Differentiability is transported from the local formula to the actual action. -/
-- Review role: BRIDGE | WholeStateResponse.hasResponse_of_local_action
theorem hasResponse_of_local_action (P : ClosureProposal Kernel E) {s : E} {f : E → E}
    {T : E →L[ℝ] E} (hact : ∀ᶠ x in 𝓝 s, P.action x = some (P.kernel, f x))
    (hf : HasFDerivAt f T s) : HasFDerivAt (P.successor) T s := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [hact] with x hx
  exact P.successor_of_output hx

/-- This rules out choosing a different response after the whole-state action is fixed. -/
-- Review role: SUPPORT | WholeStateResponse.response_unique
theorem response_unique (P : ClosureProposal Kernel E) {s : E} {T : E →L[ℝ] E}
    (hT : HasFDerivAt (P.successor) T s) : response P s = T := hT.fderiv

/-- Existing C4 analytic realization identifies a local limit formula with this response. -/
-- Review role: BRIDGE | WholeStateResponse.response_eq_of_stable_presentations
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

-- Review role: SUPPORT | WholeStateResponse.realizedPair
def realizedPair (P : ClosureProposal Kernel E) (s : E) : Kernel × E :=
  (P.action s).getD (0, 0)

/-- On a chart with exact K return, the pair derivative has zero kernel component
and retains the whole produced-state derivative. -/
-- Review role: SUPPORT | WholeStateResponse.pair_response
theorem pair_response (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hreturn : ∀ᶠ x in 𝓝 s, ∃ t, P.action x = some (P.kernel, t)) :
    HasFDerivAt (realizedPair P)
      ((0 : E →L[ℝ] Kernel).prod (response P s)) s := by
  apply ((hasFDerivAt_const P.kernel s).prodMk hdiff.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [hreturn] with x hx
  obtain ⟨t, ht⟩ := hx
  simp [realizedPair, Drk.DRK.ClosureProposal.successor, ht]

/-- C1's reproductive branch supplies exact local pair return on an open admitted chart. -/
-- Review role: SUPPORT | WholeStateResponse.pair_response_of_branch
theorem pair_response_of_branch (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : E} (hopen : ∀ᶠ x in 𝓝 s, D.admitted x)
    (hdiff : DifferentiableAt ℝ (P.successor) s) :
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
-- Review role: SUPPORT | WholeStateResponse.derivative_norm_of_local_distance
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

-- Review role: SUPPORT | WholeStateResponse.response_norm_preserved
theorem response_norm_preserved (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖P.successor x - P.successor s‖ = ‖x - s‖) (v : E) :
    ‖response P s v‖ = ‖v‖ :=
  derivative_norm_of_local_distance hdiff.hasFDerivAt hmetric v

/-- The maintained positive chart metric prevents loss of an actual first response. -/
-- Review role: SUPPORT | WholeStateResponse.response_injective
theorem response_injective (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖P.successor x - P.successor s‖ = ‖x - s‖) :
    Function.Injective (response P s) := by
  intro v w hvw
  have h := response_norm_preserved P hdiff hmetric (v - w)
  rw [map_sub, hvw, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

/-- The full action-derived response retains the dimension of the admitted variations.
Its definition as an image does not select a one-dimensional channel. -/
-- Review role: SUPPORT | WholeStateResponse.response_space_finrank
theorem response_space_finrank (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖P.successor x - P.successor s‖ = ‖x - s‖)
    (A : Submodule ℝ E) [FiniteDimensional ℝ A] :
    Module.finrank ℝ (responseSpace P s A) = Module.finrank ℝ A := by
  unfold responseSpace
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro v w hvw
  exact Subtype.ext (response_injective P hdiff hmetric hvw)

end Metric

section Channel

/-- Channel containment follows if the actual state increments stay in that
closed channel. This is a verifiable state-level condition, not a separately
supplied derivative-range field; its derivation from C3 remains open. -/
-- Review role: ALTERNATIVE | WholeStateResponse.derivative_mem_of_local_increments
theorem derivative_mem_of_local_increments {f : E → E} {s : E} {T : E →L[ℝ] E}
    (hf : HasFDerivAt f T s) (L : Submodule ℝ E) (hclosed : IsClosed (L : Set E))
    (v : E) (hincrements : ∀ᶠ t : ℝ in 𝓝 0, f (s + t • v) - f s ∈ L) : T v ∈ L := by
  have hline : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s
  have hf' : HasFDerivAt f T (s + (0 : ℝ) • v) := by simpa using hf
  have hcurve := hf'.comp_hasDerivAt 0 hline
  apply hclosed.mem_of_tendsto hcurve.tendsto_slope
  filter_upwards [hincrements.filter_mono nhdsWithin_le_nhds] with t ht
  simpa [slope_def_module] using L.smul_mem (t⁻¹) ht

-- Review role: ALTERNATIVE | WholeStateResponse.response_space_le_of_local_increments
theorem response_space_le_of_local_increments (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (A L : Submodule ℝ E) [FiniteDimensional ℝ L]
    (hincrements : ∀ v ∈ A, ∀ᶠ t : ℝ in 𝓝 0,
      P.successor (s + t • v) - P.successor s ∈ L) :
    responseSpace P s A ≤ L := by
  rintro _ ⟨v, hv, rfl⟩
  exact derivative_mem_of_local_increments hdiff.hasFDerivAt L
    L.closed_of_finiteDimensional v (hincrements v hv)

/-- Exhaustion for the computed response of the actual action. The remaining
channel obligation is explicitly on actual state increments, not an arbitrary T.
The scalar field here is REAL; this does not identify real phase with complex
horizontal response. -/
-- Review role: ALTERNATIVE | WholeStateResponse.exhaustion_of_actual_action
theorem exhaustion_of_actual_action (P : ClosureProposal Kernel E) {s : E}
    (hdiff : DifferentiableAt ℝ (P.successor) s)
    (hmetric : ∀ᶠ x in 𝓝 s,
      ‖P.successor x - P.successor s‖ = ‖x - s‖)
    (A L : Submodule ℝ E) [FiniteDimensional ℝ L] (hLA : L ≤ A)
    (hincrements : ∀ v ∈ A, ∀ᶠ t : ℝ in 𝓝 0,
      P.successor (s + t • v) - P.successor s ∈ L) : A = L := by
  have hchannel := response_space_le_of_local_increments P hdiff A L hincrements
  let f : A →ₗ[ℝ] L := ((response P s).toLinearMap.domRestrict A).codRestrict L
    (fun v => hchannel ⟨v, v.property, rfl⟩)
  have hf : Function.Injective f := by
    intro v w hvw
    exact Subtype.ext (response_injective P hdiff hmetric (congrArg Subtype.val hvw))
  letI : FiniteDimensional ℝ A := FiniteDimensional.of_injective f hf
  exact (Submodule.eq_of_le_of_finrank_le hLA
    (LinearMap.finrank_le_finrank_of_injective hf)).symm

end Channel

section GramAction

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

/-- The kernel calculated from the SAME transport as the produced-state update. -/
-- Review role: SUPPORT | WholeStateResponse.gramReturn
def gramReturn (T : H →L[ℂ] H) (z w : X) : ℂ :=
  inner ℂ (T (RKHS.kerFun H z 1)) (T (RKHS.kerFun H w 1))

/-- For this specified joint action formula, exact kernel return follows from
the actual reproductive transition. It is not another supplied Gram identity. -/
-- Review role: BRIDGE | WholeStateResponse.gram_return_of_transition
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
-- Review role: SUPPORT | WholeStateResponse.response_of_gram_action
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
-- Review role: BRIDGE | WholeStateResponse.response_metric_of_gram_action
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
-- Review role: DIAGNOSTIC | WholeStateResponse.phase_survives_gram_action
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

omit [NormedSpace ℝ E] in
/-- Predecessor admission and idempotence force admitted content to be fixed.
This is a consequence for a proposed idempotent action, not an assumption of DRK. -/
-- Review role: DIAGNOSTIC | WholeStateResponse.admitted_fixed_of_idempotent
theorem admitted_fixed_of_idempotent (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, P.successor (P.successor x) = P.successor x)
    {s : E} (hs : D.admitted s) : P.successor s = s := by
  obtain ⟨p, _, hp⟩ := D.prior hs
  have hps := P.successor_of_output hp
  rw [← hps]
  exact hid p

/-- If such an admitted domain contains a neighborhood, its response is the full
identity; predecessor admission alone has not selected a one-dimensional channel. -/
-- Review role: DIAGNOSTIC | WholeStateResponse.response_identity_of_open_admission
theorem response_identity_of_open_admission (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hid : ∀ x, P.successor (P.successor x) = P.successor x)
    {s : E} (hopen : ∀ᶠ x in 𝓝 s, D.admitted x) :
    response P s = ContinuousLinearMap.id ℝ E := by
  have heq : P.successor =ᶠ[𝓝 s] id := by
    filter_upwards [hopen] with x hx
    exact admitted_fixed_of_idempotent P D hid hx
  exact heq.fderiv_eq.trans (fderiv_id (𝕜 := ℝ) (x := s))

end Drk.DRK.WholeStateResponse
