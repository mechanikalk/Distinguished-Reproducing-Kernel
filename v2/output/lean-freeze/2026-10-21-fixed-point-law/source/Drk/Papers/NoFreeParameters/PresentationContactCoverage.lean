import Drk.Papers.NoFreeParameters.ContactScalarPullback
import Drk.Papers.NoFreeParameters.PresentationContactTransport

/-!
Finite evaluated probes can certify horizontal coverage. A linear readout
whose actual outputs include every coordinate vector covers the candidate
carrier. This is a finite calculation obligation: convergence or bijective
reindexing of presentations alone does not supply these probe values.

All probes below use the same proposal, presentation family, filter, and
readout. No spatial derivative is passed through a topological limit.
-/

noncomputable section
namespace Drk.FPL.PresentationContactCoverage

open Filter Topology

variable {H n : Type*} [AddCommGroup H] [Module ℝ H]
variable [Fintype n] [DecidableEq n]

/-- Finite preimages of the coordinate basis certify the entire real carrier. -/
-- Review role: SUPPORT | PresentationContactCoverage.surjective_of_coordinate_probes
theorem surjective_of_coordinate_probes (Phi : H →ₗ[ℝ] (n → ℝ))
    (probe : n → H) (hprobe : ∀ j, Phi (probe j) = Pi.single j 1) :
    Function.Surjective Phi := by
  intro y
  refine ⟨∑ j, y j • probe j, ?_⟩
  simp only [map_sum, map_smul, hprobe]
  ext i
  simp [Pi.single_apply, Finset.sum_apply]

/-- Calculate finite probe coverage from the actual evaluation stages.
The nonzero coordinate targets must be established for these stages; they
are not a consequence of uniqueness of their common limit. -/
-- Review role: BRIDGE | PresentationContactCoverage.surjective_of_realized_probes
theorem surjective_of_realized_probes
    {Kernel State I : Type*} [Zero Kernel] [TopologicalSpace (Kernel × State)]
    (D : DRK.Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l] (P : DRK.ClosureProposal Kernel State)
    (hreal : DRK.Analytic.Realizes D l P)
    (source : H → State) (output : H → Kernel × State)
    (hout : ∀ x, P.action (source x) = some (output x))
    (readout : Kernel × State → (n → ℝ)) (hr : Continuous readout)
    (Phi : H →ₗ[ℝ] (n → ℝ)) (hreadout : ∀ x, readout (output x) = Phi x)
    (probe : n → H)
    (hprobe : ∀ j, ∃ p : D.presentation (source (probe j)),
      ∀ᶠ k in l, readout (D.value (source (probe j)) p k) = Pi.single j 1) :
    Function.Surjective Phi := by
  apply surjective_of_coordinate_probes Phi probe
  intro j
  obtain ⟨p, hp⟩ := hprobe j
  have ht := (hr.tendsto _).comp ((hreal _ _).mp (hout (probe j)) p)
  have hc : Tendsto (fun k => readout (D.value (source (probe j)) p k))
      l (𝓝 (Pi.single j (1 : ℝ))) :=
    tendsto_const_nhds.congr' (by filter_upwards [hp] with k hk; exact hk.symm)
  rw [← hreadout]
  exact tendsto_nhds_unique ht hc

/-- Feed calculated probe values and evaluated transport of the SAME realized
readout directly to the contact obstruction. Coverage and horizontal
intertwining are conclusions of those calculations, not extra premises.
The pullback, nonzero source energy, and required symmetry-stage identities
remain explicit construction obligations. No field is selected here. -/
-- Review role: MAIN | PresentationContactCoverage.no_contact_model_of_realized_stages
theorem no_contact_model_of_realized_stages
    {Kernel State I k G : Type*} [Zero Kernel] [TopologicalSpace (Kernel × State)]
    (D : DRK.Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l] (P : DRK.ClosureProposal Kernel State)
    (hreal : DRK.Analytic.Realizes D l P)
    (source : H → State) (output : H → Kernel × State)
    (hout : ∀ x, P.action (source x) = some (output x))
    (readout : Kernel × State → (n → ℝ)) (hr : Continuous readout)
    (Phi : H →ₗ[ℝ] (n → ℝ)) (hreadout : ∀ x, readout (output x) = Phi x)
    (probe : n → H)
    (hprobe : ∀ j, ∃ p : D.presentation (source (probe j)),
      ∀ᶠ k in l, readout (D.value (source (probe j)) p k) = Pi.single j 1)
    (omega : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell : (k → ℝ) →ₗ[ℝ] ℝ)
    (rho : G → (k → ℝ) ≃ₗ[ℝ] (k → ℝ))
    (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    (A : G → Matrix n n ℝ) (U : G → H →ₗ[ℝ] H)
    (hpull : ∀ x y, ell (beta (Phi x) (Phi y)) = omega x y)
    (hstage : ∀ g x, ∃ p : D.presentation (source x),
      ∃ q : D.presentation (source (U g x)), ∀ᶠ j in l,
        (A g).mulVec (readout (D.value (source x) p j)) =
          readout (D.value (source (U g x)) q j))
    (homega : ∀ g x y, omega (U g x) (U g y) = omega x y)
    (hA : ∀ g, (A g).transpose * A g = 1)
    (hbeta : ∀ g x y, beta ((A g).mulVec x) ((A g).mulVec y) = rho g (beta x y))
    (hnonzero : ∃ x y, omega x y ≠ 0) : False := by
  apply ContactScalarPullback.no_nonzero_contact_model omega beta ell Phi rho hno A U hpull
    (surjective_of_realized_probes D l P hreal source output hout readout hr
      Phi hreadout probe hprobe)
  · intro g
    exact PresentationContactTransport.intertwining_of_realized_readout
      D l P hreal source output hout readout hr Phi hreadout
      (U g) (A g).toLin' (A g).toLin'.continuous_of_finiteDimensional (hstage g)
  · exact homega
  · exact hA
  · exact hbeta
  · exact hnonzero

end Drk.FPL.PresentationContactCoverage
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
