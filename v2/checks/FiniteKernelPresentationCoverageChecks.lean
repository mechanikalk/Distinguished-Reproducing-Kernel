import Drk.Papers.NoFreeParameters.FiniteKernelPresentationCoverage

noncomputable section
open Drk.DRK Drk.FPL Filter Topology
open FiniteKernelPresentationCoverage
open scoped RealInnerProductSpace

#print axioms gram_energy_nonneg
#print axioms energy_nonneg_of_pairing_limits
#print axioms energy_nonneg_of_actual_output
#print axioms not_admitted_of_negative_energy
#print axioms octonionicReadout_continuous
#print axioms octonionic_not_admitted

-- A positive control: arbitrary finite real Hilbert evaluations pass, with
-- no restriction on dimension, geometric labels or shape of coefficients.
example {α H : Type*} [Fintype α] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : α → ℝ) (v : α → H) :
    0 ≤ energy c (fun a b => inner ℝ (v a) (v b)) :=
  gram_energy_nonneg c v

-- Vectors need not converge: only the finitely many evaluated pairings do.
-- This impossibility has no global operator or convolution hypothesis.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → OctonionicCubicEndpointFiniteObstruction.Packet → H)
    (h : ∀ a b, Tendsto (fun j => inner ℝ (v j a) (v j b)) atTop
      (𝓝 ((OctonionicCubicEndpoint.kernel
        (OctonionicCubicEndpointFiniteObstruction.probe a)
        (OctonionicCubicEndpointFiniteObstruction.probe b)).1))) : False := by
  have hp := energy_nonneg_of_pairing_limits atTop
    OctonionicCubicEndpointFiniteObstruction.coefficient v _ h
  change 0 ≤ OctonionicCubicEndpointFiniteObstruction.energy at hp
  rw [OctonionicCubicEndpointFiniteObstruction.negative_energy] at hp
  norm_num at hp

-- The literal finite values are calculated directly for the actual kernel;
-- no equality of a candidate action to the convolution constructor occurs.
example (a b : OctonionicCubicEndpointFiniteObstruction.Packet) :
    octonionicReadout OctonionicConvolutionReturn.interiorKernel a b =
      (OctonionicCubicEndpoint.kernel
        (OctonionicCubicEndpointFiniteObstruction.probe a)
        (OctonionicCubicEndpointFiniteObstruction.probe b)).1 := rfl

-- The action may be unspecified. The only stage information is its real
-- finite Gram readout. Prior production is obtained from the same domain.
example {S H : Type*} [TopologicalSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ClosureProposal
      (OctonionicConvolutionReturn.Ball → OctonionicConvolutionReturn.Ball →
        OctonionicBoundaryObstruction.Horizontal) S)
    (D : P.AdmittedDomain)
    (A : Analytic.Presentations S
      ((OctonionicConvolutionReturn.Ball → OctonionicConvolutionReturn.Ball →
        OctonionicBoundaryObstruction.Horizontal) × S) ℕ)
    (hreal : Analytic.Realizes A atTop P)
    (hkernel : P.kernel = OctonionicConvolutionReturn.interiorKernel)
    (hstage : ∀ s, D.admitted s → ∃ p : A.presentation s,
      ∃ v : ℕ → OctonionicCubicEndpointFiniteObstruction.Packet → H,
      ∀ a b, ∀ᶠ j in atTop,
        octonionicReadout (A.value s p j).1 a b = inner ℝ (v j a) (v j b))
    (s : S) : ¬ D.admitted s := by
  apply octonionic_not_admitted P D A atTop hreal _ hstage s
  intro a b
  rw [hkernel]
  rfl

-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
