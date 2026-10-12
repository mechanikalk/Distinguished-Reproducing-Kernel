-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse

/-!
Response retained in Σ′ under exact pair-valued reproduction.

DRK §§2–4 assigns response and residue to the produced state while requiring
exact K return and renewed admission. Published FPL's "Boundary Response"
uses the same component distinction. We prove it for actual output curves,
including every step of the same recursive history.

No tangent subspace, absorber line, cyclicity, future detection, rank bound,
or ambient openness is assumed. Response sets below are calculated from the
actual action on differentiable admitted curves. They are not renamed C7:
geometric boundary identification and single-channel exhaustion are distinct
claims, not consequences asserted by this module.
-/

noncomputable section
namespace Drk.DRK.ProducedResponse

open Filter Topology WholeStateResponse RecursiveResponse

variable {Kernel E : Type*}
    [NormedAddCommGroup Kernel] [NormedSpace ℝ Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ Kernel] [NormedSpace ℝ E] in
/-- The actual pair on the branch, with its full produced-state component. -/
-- Review role: SUPPORT | ProducedResponse.realized_pair_of_admitted
theorem realized_pair_of_admitted (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) {s : E}
    (hs : D.admitted s) :
    realizedPair P s = (P.kernel, P.successor s) := by
  have hout : P.action s = some (P.kernel, P.successor s) :=
    (produced_transition P D B hs).2.1
  simp only [realizedPair, hout, Option.getD_some]

/-- Along any admitted curve, exact return is precisely zero K variation
with the actual Σ′ variation retained. No openness or derivative of the
action off the admitted curve is required. -/
-- Review role: SUPPORT | ProducedResponse.pair_hasDerivAt_iff
theorem pair_hasDerivAt_iff (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) {γ : ℝ → E}
    (hadm : ∀ᶠ t in 𝓝 0, D.admitted (γ t)) {r : Kernel × E} :
    HasDerivAt (fun t => realizedPair P (γ t)) r 0 ↔
      r.1 = 0 ∧ HasDerivAt (fun t => P.successor (γ t)) r.2 0 := by
  have heq : (fun t => realizedPair P (γ t)) =ᶠ[𝓝 0]
      (fun t => (P.kernel, P.successor (γ t))) := by
    filter_upwards [hadm] with t ht
    exact realized_pair_of_admitted P D B ht
  constructor
  · intro h
    have h' := h.congr_of_eventuallyEq heq.symm
    have hf := (ContinuousLinearMap.fst ℝ Kernel E).hasFDerivAt.comp_hasDerivAt 0 h'
    have hs := (ContinuousLinearMap.snd ℝ Kernel E).hasFDerivAt.comp_hasDerivAt 0 h'
    exact ⟨hf.unique (hasDerivAt_const (0 : ℝ) P.kernel), hs⟩
  · rintro ⟨hk, hs⟩
    have hp : HasDerivAt (fun t => (P.kernel, P.successor (γ t))) (0, r.2) 0 :=
      (hasDerivAt_const (0 : ℝ) P.kernel).prodMk hs
    have h := hp.congr_of_eventuallyEq heq
    simpa only [← hk, Prod.mk.eta] using h

/-- The realized response set is formed from admitted differentiable input
curves and the derivative of the given actual output. No rank is supplied. -/
-- Review role: SUPPORT | ProducedResponse.responseSet
def responseSet {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : ClosureProposal Kernel E) (D : P.AdmittedDomain) (f : E → G) (s : E) : Set G :=
  {r | ∃ γ : ℝ → E, ∃ v : E, γ 0 = s ∧ HasDerivAt γ v 0 ∧
    (∀ᶠ t in 𝓝 0, D.admitted (γ t)) ∧ HasDerivAt (fun t => f (γ t)) r 0}

/-- All and only actual pair responses are actual produced-state responses
embedded as (0,w). This is an equality of computed response sets, not a
one-channel assumption or a projection discarding part of Σ′. -/
-- Review role: BRIDGE | ProducedResponse.pair_responseSet_eq
theorem pair_responseSet_eq (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) (s : E) :
    responseSet P D (realizedPair P) s =
      (fun w : E => ((0 : Kernel), w)) '' responseSet P D (P.successor) s := by
  ext r
  constructor
  · rintro ⟨γ, v, hγ, hd, hadm, hp⟩
    obtain ⟨hk, hs⟩ := (pair_hasDerivAt_iff P D B hadm).mp hp
    exact ⟨r.2, ⟨γ, v, hγ, hd, hadm, hs⟩, by simp only [← hk, Prod.mk.eta]⟩
  · rintro ⟨w, ⟨γ, v, hγ, hd, hadm, hs⟩, rfl⟩
    exact ⟨γ, v, hγ, hd, hadm, (pair_hasDerivAt_iff P D B hadm).mpr ⟨rfl, hs⟩⟩

omit [NormedSpace ℝ Kernel] in
/-- Renewed admission retains the produced response as an admitted next-input
variation, with no restriction to a scalar orbit. -/
-- Review role: SUPPORT | ProducedResponse.produced_response_admitted
theorem produced_response_admitted (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) {s w : E}
    (hw : w ∈ responseSet P D (P.successor) s) :
    AdmittedVariation P D (P.successor s) w := by
  obtain ⟨γ, _, hγ, _, hadm, hs⟩ := hw
  refine ⟨fun t => P.successor (γ t), congrArg (P.successor) hγ, hs, ?_⟩
  filter_upwards [hadm] with t ht
  exact (produced_transition P D B ht).2.2

/-- At every return of the SAME admitted curve, the pair response is zero in K
and exactly the next transported state variation in Σ′. -/
-- Review role: SUPPORT | ProducedResponse.recursive_pair_response
theorem recursive_pair_response (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (P.successor) s)
    {γ : ℝ → E} {s v : E} (hγ : γ 0 = s) (hd : HasDerivAt γ v 0)
    (hadm : ∀ᶠ t in 𝓝 0, D.admitted (γ t)) (n : ℕ) :
    HasDerivAt (fun t => realizedPair P (orbit P n (γ t)))
      (0, transport P (n + 1) s v) 0 := by
  have hs : D.admitted s := hγ ▸ hadm.self_of_nhds
  have hadmn : ∀ᶠ t in 𝓝 0, D.admitted (orbit P n (γ t)) := by
    filter_upwards [hadm] with t ht
    exact orbit_admitted P D B ht n
  apply (pair_hasDerivAt_iff P D B hadmn).mpr
  refine ⟨rfl, ?_⟩
  have hf := hasFDerivAt_orbit P D B hdiff hs (n + 1)
  rw [← hγ] at hf
  simpa only [Function.comp_def, hγ, orbit, Function.iterate_succ_apply'] using
    hf.comp_hasDerivAt 0 hd

/-- The response set retains the recursively transported direction, and the
next state admits it. No additional future-detection test is needed. -/
-- Review role: BRIDGE | ProducedResponse.recursive_pair_response_mem
theorem recursive_pair_response_mem (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (P.successor) s)
    {s v : E} (hv : AdmittedVariation P D s v) (n : ℕ) :
    (0, transport P (n + 1) s v) ∈
      responseSet P D (realizedPair P) (orbit P n s) ∧
    AdmittedVariation P D (orbit P (n + 1) s) (transport P (n + 1) s v) := by
  refine ⟨?_, hv.iterate B hdiff (n + 1)⟩
  have hs := hv.admitted
  obtain ⟨γ, hγ, hd, hadm⟩ := hv
  refine ⟨fun t => orbit P n (γ t), transport P n s v,
    congrArg (orbit P n) hγ, ?_, ?_,
    recursive_pair_response P D B hdiff hγ hd hadm n⟩
  · have hf := hasFDerivAt_orbit P D B hdiff hs n
    rw [← hγ] at hf
    simpa only [hγ] using hf.comp_hasDerivAt 0 hd
  · filter_upwards [hadm] with t ht
    exact orbit_admitted P D B ht n

omit [NormedSpace ℝ Kernel] in
/-- A readout recovering the SAME actual recursive response cannot vanish.
Differentiability, local metric preservation, and this recovery identity are
explicit construction hypotheses; no universal H/O supplier is asserted.
Recovery need only preserve zero and identify this one response, with no global
injectivity or confinement of the whole produced response space. -/
-- Review role: BRIDGE | ProducedResponse.readout_nonzero_of_recursive_response
theorem readout_nonzero_of_recursive_response {V : Type*} [Zero V]
    (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s → DifferentiableAt ℝ (P.successor) s)
    (hmetric : ∀ s, D.admitted s → ∀ᶠ x in 𝓝 s,
      ‖P.successor x - P.successor s‖ = ‖x - s‖)
    {s v : E} (hv : AdmittedVariation P D s v) (hv0 : v ≠ 0)
    (n : ℕ) (c : V) (recover : V → E) (recover_zero : recover 0 = 0)
    (hidentify : recover c = transport P (n + 1) s v) : c ≠ 0 := by
  intro hc
  apply transport_ne_zero P D B hdiff hmetric hv.admitted hv0 (n + 1)
  rw [← hidentify, hc, recover_zero]

end Drk.DRK.ProducedResponse
