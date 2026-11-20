import Drk.Papers.DistinguishedReproducingKernel.Analytic

/-!
Real contact readout transport from the evaluated values of the same allowed
presentations. Continuous finite readouts pass through the limit first;
their identification with a real-linear contact map then supplies horizontal
intertwining. No spatial derivative is commuted with a presentation limit.

Only calculated stage equations are transferred. Invertibility of individual
stages, horizontal coverage, and lifts of all candidate isotropies are not
inferred from convergence. The algebraic range results require actual source
and target linear equivalences and the derived intertwining identity.
-/

noncomputable section
namespace Drk.FPL.PresentationContactTransport

open Filter Topology Drk.DRK

section Limits

variable {E I : Type*} [AddCommGroup E] [Module ℝ E]
variable [TopologicalSpace E] [T2Space E]

/-- A calculated eventual equation between two finite readouts survives
their limits under a continuous real-linear target action. -/
-- Review role: BRIDGE | PresentationContactTransport.transport_of_stage_limits
theorem transport_of_stage_limits (l : Filter I) [NeBot l]
    (A : E →ₗ[ℝ] E) (hA : Continuous A) (f g : I → E) (x y : E)
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (hstage : ∀ᶠ j in l, A (f j) = g j) : A x = y := by
  have ht := (hA.tendsto x).comp hf
  exact tendsto_nhds_unique (ht.congr' hstage) hg

variable {K S H : Type*} [Zero K] [TopologicalSpace (K × S)]
variable [AddCommGroup H] [Module ℝ H]

/-- Two allowed presentations at the actual source and transported source
identify horizontal intertwining through their continuous readouts. The
eventual stage calculation, not determinism alone, supplies covariance. -/
-- Review role: MAIN | PresentationContactTransport.intertwining_of_realized_readout
theorem intertwining_of_realized_readout
    (D : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes D l P)
    (source : H → S) (output : H → K × S)
    (hout : ∀ x, P.action (source x) = some (output x))
    (readout : K × S → E) (hr : Continuous readout)
    (Phi : H →ₗ[ℝ] E) (hreadout : ∀ x, readout (output x) = Phi x)
    (U : H →ₗ[ℝ] H) (A : E →ₗ[ℝ] E) (hA : Continuous A)
    (hstage : ∀ x, ∃ p : D.presentation (source x),
      ∃ q : D.presentation (source (U x)), ∀ᶠ j in l,
        A (readout (D.value (source x) p j)) =
          readout (D.value (source (U x)) q j)) :
    ∀ x, A (Phi x) = Phi (U x) := by
  intro x
  obtain ⟨p, q, hpq⟩ := hstage x
  have hp := (hr.tendsto (output x)).comp ((hreal (source x) (output x)).mp (hout x) p)
  have hq := (hr.tendsto (output (U x))).comp
    ((hreal (source (U x)) (output (U x))).mp (hout (U x)) q)
  rw [hreadout] at hp hq
  exact transport_of_stage_limits l A hA
    (fun j => readout (D.value (source x) p j))
    (fun j => readout (D.value (source (U x)) q j))
    (Phi x) (Phi (U x)) hp hq hpq

end Limits

section Range

variable {H E : Type*} [AddCommGroup H] [Module ℝ H]
variable [AddCommGroup E] [Module ℝ E]
variable (Phi : H →ₗ[ℝ] E)

/-- Intertwining descends through the contact identification's nullspace;
no injectivity or surjectivity of the identification is required. -/
-- Review role: BRIDGE | PresentationContactTransport.kernel_preserved
theorem kernel_preserved (U : H →ₗ[ℝ] H) (A : E →ₗ[ℝ] E)
    (hcov : ∀ x, A (Phi x) = Phi (U x)) {x : H}
    (hx : x ∈ LinearMap.ker Phi) : U x ∈ LinearMap.ker Phi := by
  change Phi (U x) = 0
  rw [← hcov, LinearMap.mem_ker.mp hx, map_zero]

/-- Actual invertible transports reverse the same intertwining identity.
This does not infer invertibility of a limit from invertible stages. -/
-- Review role: BRIDGE | PresentationContactTransport.inverse_intertwining
theorem inverse_intertwining (U : H ≃ₗ[ℝ] H) (A : E ≃ₗ[ℝ] E)
    (hcov : ∀ x, A (Phi x) = Phi (U x)) (x : H) :
    A.symm (Phi x) = Phi (U.symm x) := by
  apply A.injective
  simpa only [LinearEquiv.apply_symm_apply] using (hcov (U.symm x)).symm

/-- The represented horizontal range is preserved in both directions by
the same actual invertible transports. It need not be the whole target. -/
-- Review role: BRIDGE | PresentationContactTransport.range_transport_iff
theorem range_transport_iff (U : H ≃ₗ[ℝ] H) (A : E ≃ₗ[ℝ] E)
    (hcov : ∀ x, A (Phi x) = Phi (U x)) (y : E) :
    A y ∈ LinearMap.range Phi ↔ y ∈ LinearMap.range Phi := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨U.symm x, ?_⟩
    rw [← inverse_intertwining Phi U A hcov x, hx, LinearEquiv.symm_apply_apply]
  · rintro ⟨x, rfl⟩
    exact ⟨U x, (hcov x).symm⟩

end Range
end Drk.FPL.PresentationContactTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
