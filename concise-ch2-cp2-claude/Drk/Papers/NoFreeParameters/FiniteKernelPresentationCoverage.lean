import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Drk.Papers.NoFreeParameters.OctonionicConvolutionReturn
import Mathlib.Topology.Order.OrderClosed

/-!
Finite evaluation coverage, without identifying a whole reproductive action.
Real Gram values at presentation stages have nonnegative finite energy. Their
pointwise scalar limits retain that inequality. Realizes and the existing
prior-production clause then force it on the maintained kernel itself.

For the seventeen octonionic probes this rules out ANY action whose maintained
finite kernel readout is the calculated literal endpoint and whose allowed
stages have the displayed Gram readouts. The action need not be the guarded
convolution constructor. No derivative is passed through a limit, and neither
a global Hilbert-space limit nor a common operator formula is required.

The finite readout identifications remain explicit construction obligations:
Realizes alone specifies convergence, not Gram generation or the numerical
values of the maintained kernel. This is a coverage reduction, not a proof
that every putative H/O geometry has those readouts.
-/

noncomputable section
namespace Drk.FPL.FiniteKernelPresentationCoverage

open Filter Topology Drk.DRK
open scoped BigOperators RealInnerProductSpace

/-- One finite quadratic readout, using fixed real test coefficients. -/
-- Review role: SUPPORT | FiniteKernelPresentationCoverage.energy
def energy {α : Type*} [Fintype α] (c : α → ℝ) (G : α → α → ℝ) : ℝ :=
  ∑ a, ∑ b, c a * c b * G a b

/-- Positivity comes from the actual stage vectors and their real metric. -/
-- Review role: BRIDGE | FiniteKernelPresentationCoverage.gram_energy_nonneg
theorem gram_energy_nonneg {α H : Type*} [Fintype α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : α → ℝ) (v : α → H) :
    0 ≤ energy c (fun a b => inner ℝ (v a) (v b)) := by
  have h := real_inner_self_nonneg (x := ∑ a, c a • v a)
  rw [sum_inner] at h
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h
  exact h

/-- Scalar pairing convergence suffices; no convergence of the vectors in
their Hilbert norm is assumed. -/
-- Review role: BRIDGE | FiniteKernelPresentationCoverage.energy_nonneg_of_pairing_limits
theorem energy_nonneg_of_pairing_limits {α I H : Type*} [Fintype α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (l : Filter I) [NeBot l] (c : α → ℝ) (v : I → α → H)
    (G : α → α → ℝ)
    (hlimit : ∀ a b, Tendsto (fun j => inner ℝ (v j a) (v j b)) l (𝓝 (G a b))) :
    0 ≤ energy c G := by
  have he : Tendsto (fun j => energy c (fun a b => inner ℝ (v j a) (v j b)))
      l (𝓝 (energy c G)) := by
    unfold energy
    apply tendsto_finset_sum
    intro a _
    apply tendsto_finset_sum
    intro b _
    exact tendsto_const_nhds.mul (hlimit a b)
  exact ge_of_tendsto he (Eventually.of_forall (fun j => gram_energy_nonneg c (v j)))

/-- One allowed presentation and its calculated finite Gram readouts suffice
to constrain the actual maintained kernel at an exact event. -/
-- Review role: MAIN | FiniteKernelPresentationCoverage.energy_nonneg_of_actual_output
theorem energy_nonneg_of_actual_output
    {K S I α H : Type*} [Zero K] [TopologicalSpace K] [TopologicalSpace S]
    [Fintype α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ClosureProposal K S) (A : Analytic.Presentations S (K × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes A l P)
    (readout : K → α → α → ℝ) (hc : ∀ a b, Continuous (fun k => readout k a b))
    (c : α → ℝ) {s t : S} (hout : P.action s = some (P.kernel, t))
    (p : A.presentation s) (v : I → α → H)
    (hstage : ∀ a b, ∀ᶠ j in l,
      readout (A.value s p j).1 a b = inner ℝ (v j a) (v j b)) :
    0 ≤ energy c (readout P.kernel) := by
  apply energy_nonneg_of_pairing_limits l c v
  intro a b
  have h := ((hc a b).comp continuous_fst).tendsto (P.kernel, t)
  exact (h.comp (((hreal s (P.kernel, t)).mp hout) p)).congr' (hstage a b)

/-- Prior admission supplies the exact event. Both the state and the stage
used in the calculation belong to that actual predecessor. -/
-- Review role: MAIN | FiniteKernelPresentationCoverage.not_admitted_of_negative_energy
theorem not_admitted_of_negative_energy
    {K S I α H : Type*} [Zero K] [TopologicalSpace K] [TopologicalSpace S]
    [Fintype α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ClosureProposal K S) (D : P.AdmittedDomain)
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (hreal : Analytic.Realizes A l P)
    (readout : K → α → α → ℝ) (hc : ∀ a b, Continuous (fun k => readout k a b))
    (c : α → ℝ) (hnegative : energy c (readout P.kernel) < 0)
    (hstage : ∀ s, D.admitted s → ∃ p : A.presentation s, ∃ v : I → α → H,
      ∀ a b, ∀ᶠ j in l,
        readout (A.value s p j).1 a b = inner ℝ (v j a) (v j b))
    (s : S) : ¬ D.admitted s := by
  intro hs
  obtain ⟨r, hr, hout⟩ := D.prior hs
  obtain ⟨p, v, hv⟩ := hstage r hr
  exact (not_lt_of_ge (energy_nonneg_of_actual_output P A l hreal
    readout hc c hout p v hv)) hnegative

open OctonionicBoundaryObstruction OctonionicCubicEndpointFiniteObstruction

/-- The seventeen raw kernel values, all at strictly interior labels. -/
-- Review role: SUPPORT | FiniteKernelPresentationCoverage.octonionicReadout
def octonionicReadout
    (K : OctonionicConvolutionReturn.Ball → OctonionicConvolutionReturn.Ball → Horizontal)
    (a b : Packet) : ℝ :=
  (K ⟨probe a, probes_inside a⟩ ⟨probe b, probes_inside b⟩).1

/-- Continuity is just point evaluation and real coordinate projection;
it is not continuity of a spatial derivative decoder. -/
-- Review role: BRIDGE | FiniteKernelPresentationCoverage.octonionicReadout_continuous
theorem octonionicReadout_continuous (a b : Packet) :
    Continuous (fun K => octonionicReadout K a b) := by
  unfold octonionicReadout
  fun_prop

/-- The O exclusion applies to an arbitrary realized proposal once its
finite maintained readouts and Gram-generated stages are calculated. No
identification with the convolution action or global kernel is required. -/
-- Review role: MAIN | FiniteKernelPresentationCoverage.octonionic_not_admitted
theorem octonionic_not_admitted
    {S I H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ClosureProposal
      (OctonionicConvolutionReturn.Ball → OctonionicConvolutionReturn.Ball → Horizontal) S)
    (D : P.AdmittedDomain)
    (A : Analytic.Presentations S
      ((OctonionicConvolutionReturn.Ball → OctonionicConvolutionReturn.Ball → Horizontal) × S) I)
    (l : Filter I) [NeBot l] (hreal : Analytic.Realizes A l P)
    (hvalues : ∀ a b, octonionicReadout P.kernel a b =
      (OctonionicCubicEndpoint.kernel (probe a) (probe b)).1)
    (hstage : ∀ s, D.admitted s → ∃ p : A.presentation s, ∃ v : I → Packet → H,
      ∀ a b, ∀ᶠ j in l,
        octonionicReadout (A.value s p j).1 a b = inner ℝ (v j a) (v j b))
    (s : S) : ¬ D.admitted s := by
  apply not_admitted_of_negative_energy P D A l hreal octonionicReadout
    octonionicReadout_continuous coefficient _ hstage s
  unfold energy
  simp_rw [hvalues]
  change OctonionicCubicEndpointFiniteObstruction.energy < 0
  rw [negative_energy]
  norm_num

end Drk.FPL.FiniteKernelPresentationCoverage
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
