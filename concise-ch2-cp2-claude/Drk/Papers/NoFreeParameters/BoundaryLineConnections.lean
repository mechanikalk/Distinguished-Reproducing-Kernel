-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.BoundaryInvariantLine
import Drk.Papers.NoFreeParameters.ScalarResponse
import Drk.Papers.DistinguishedReproducingKernel.SpecificationSymmetry

/-!
The original paper's invariant REAL response-line obstruction, connected to
unique specified outputs and actual allowed-presentation limits.

The line readout is applied after output equality has been established; no
topology on the space of submodules and no differentiation through a limit are
needed. The symmetries must fix the COMPLETE generating input. The covariance
of the evaluated presentations and of the line readout are construction
identities, not consequences of determinism alone.

These bridges do not assert that every produced state has a one-dimensional
boundary response. A field-neutral primitive-line construction, identification
with the geometric vertical layer, and classification coverage remain explicit.
-/

noncomputable section
namespace Drk.FPL.BoundaryLineConnections

open Drk.DRK BoundaryInvariantLine

variable {G V State Y : Type*} [AddCommGroup V] [Module ℝ V]

/-- A covariant line readout of the unique output is invariant under every
symmetry fixing the full source of that specification. -/
-- Review role: BRIDGE | BoundaryLineConnections.readout_invariant_of_specification
theorem readout_invariant_of_specification
    (rho : G → V ≃ₗ[ℝ] V) (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    {s : State} {y : Y} (hfixed : ∀ g, stateMap g s = s) (hy : R s y)
    (readout : Y → Submodule ℝ V)
    (hreadout : ∀ g y x, x ∈ readout y → rho g x ∈ readout (outputMap g y)) :
    Invariant rho (readout y) := by
  intro g x hx
  have houtput := SpecificationSymmetry.relation_output_fixed R hunique
    (stateMap g) (outputMap g) (hpreserves g) (hfixed g) hy
  simpa only [houtput] using hreadout g y x hx

/-- No invariant real line means no such unique specified rank-one output.
The rank requirement concerns the decoded primitive response, not the number
of output states or an exterior determinant line. -/
-- Review role: MAIN | BoundaryLineConnections.specified_rank_one_output_excluded
theorem specified_rank_one_output_excluded
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ HasInvariantLine rho)
    (R : State → Y → Prop)
    (hunique : ∀ {s x y}, R s x → R s y → x = y)
    (stateMap : G → State → State) (outputMap : G → Y → Y)
    (hpreserves : ∀ g, ∀ {s y}, R s y → R (stateMap g s) (outputMap g y))
    {s : State} {y : Y} (hfixed : ∀ g, stateMap g s = s)
    (readout : Y → Submodule ℝ V)
    (hreadout : ∀ g y x, x ∈ readout y → rho g x ∈ readout (outputMap g y))
    (hrank : Module.finrank ℝ (readout y) = 1) : ¬ R s y := by
  intro hy
  exact hno ⟨readout y, hrank,
    readout_invariant_of_specification rho R hunique stateMap outputMap
      hpreserves hfixed hy readout hreadout⟩

section Presentations

open Filter Topology

variable {Kernel I : Type*} [Zero Kernel]
    [TopologicalSpace (Kernel × State)] [T2Space (Kernel × State)]

/-- Reversible transport of allowed presentations fixes the actual output;
its covariant readout then gives the invariant real subspace. -/
-- Review role: BRIDGE | BoundaryLineConnections.actual_readout_invariant
theorem actual_readout_invariant
    (rho : G → V ≃ₗ[ℝ] V)
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (stateEquiv : G → State ≃ State)
    (outputEquiv : G → (Kernel × State) ≃ₜ (Kernel × State))
    (presentationEquiv : ∀ g s, A.presentation s ≃ A.presentation (stateEquiv g s))
    (hvalue : ∀ g s p i, A.value (stateEquiv g s) (presentationEquiv g s p) i =
      outputEquiv g (A.value s p i))
    {s : State} {y : Kernel × State} (hfixed : ∀ g, stateEquiv g s = s)
    (hy : P.action s = some y)
    (readout : (Kernel × State) → Submodule ℝ V)
    (hreadout : ∀ g y x, x ∈ readout y → rho g x ∈ readout (outputEquiv g y)) :
    Invariant rho (readout y) := by
  intro g x hx
  have houtput := A.stable_output_fixed l (stateEquiv g) (outputEquiv g)
    (presentationEquiv g) (hvalue g) (hfixed g) ((hreal s y).mp hy)
  simpa only [houtput] using hreadout g y x hx

/-- The field-independent presentation endpoint excludes a rank-one actual
response under a representation with no invariant real line. -/
-- Review role: MAIN | BoundaryLineConnections.actual_rank_one_output_excluded
theorem actual_rank_one_output_excluded
    (rho : G → V ≃ₗ[ℝ] V) (hno : ¬ HasInvariantLine rho)
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    (stateEquiv : G → State ≃ State)
    (outputEquiv : G → (Kernel × State) ≃ₜ (Kernel × State))
    (presentationEquiv : ∀ g s, A.presentation s ≃ A.presentation (stateEquiv g s))
    (hvalue : ∀ g s p i, A.value (stateEquiv g s) (presentationEquiv g s p) i =
      outputEquiv g (A.value s p i))
    {s : State} {y : Kernel × State} (hfixed : ∀ g, stateEquiv g s = s)
    (readout : (Kernel × State) → Submodule ℝ V)
    (hreadout : ∀ g y x, x ∈ readout y → rho g x ∈ readout (outputEquiv g y))
    (hrank : Module.finrank ℝ (readout y) = 1) : P.action s ≠ some y := by
  intro hy
  exact hno ⟨readout y, hrank, actual_readout_invariant rho A l P hreal
    stateEquiv outputEquiv presentationEquiv hvalue hfixed hy readout hreadout⟩

end Presentations

section ScalarDefect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

/-- A nonzero invariant scalar response constructs the line by Riesz
representation. This supplies its rank, without assuming a rank-one subspace.
Its identification with the primitive geometric boundary response is separate. -/
-- Review role: BRIDGE | BoundaryLineConnections.line_of_scalar_response
theorem line_of_scalar_response (rho : G → H ≃ₗᵢ[ℝ] H)
    (r : H →L[ℝ] ℝ) (hr : r ≠ 0)
    (hinv : ∀ g v, r (rho g v) = r v) :
    HasInvariantLine (fun g => (rho g).toLinearEquiv) := by
  refine ⟨ScalarResponse.absorber r, ScalarResponse.absorber_rank_one r hr, ?_⟩
  intro g v hv
  exact ScalarResponse.absorber_preserved r (rho g) (hinv g) hv

/-- A representation with no invariant real line admits no nonzero invariant
continuous real scalar response. -/
-- Review role: MAIN | BoundaryLineConnections.scalar_response_zero
theorem scalar_response_zero (rho : G → H ≃ₗᵢ[ℝ] H)
    (hno : ¬ HasInvariantLine (fun g => (rho g).toLinearEquiv))
    (r : H →L[ℝ] ℝ) (hinv : ∀ g v, r (rho g v) = r v) : r = 0 := by
  by_contra hr
  exact hno (line_of_scalar_response rho r hr hinv)

end ScalarDefect
end Drk.FPL.BoundaryLineConnections
