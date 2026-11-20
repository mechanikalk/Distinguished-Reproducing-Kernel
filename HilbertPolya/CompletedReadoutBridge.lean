import HilbertPolya.DiagonalDirichletBridge
import HilbertPolya.DualFaceBinomialBridge
import HilbertPolya.NoncompactMomentResolvent
import HilbertPolya.DeformedProjectorHardy
import HilbertPolya.EndpointTransportSuppliers

/-!
Native completed-readout certificates and the existing spectral interfaces.

The native finite endpoint zero supplies positive-energy admission through the
proved Hardy bound. This module connects that certificate to reflection,
conjugation, the formal response eigenjet, simple roots, and four-marker balance.
Endpoint vanishing also excludes the zero Casimir, poles and threshold, and
supplies unitary four-channel transport with fourth power equal to identity.
The moment and quotient also satisfy the reflection/conjugation predicate;
these symmetries alone do not assert energy admission at their zeros.

The endpoint certificates derive their energy and transport properties from
the calculated endpoint equation. Obsolete wrappers with independently supplied
packet adjointness, cycle unitarity or weak matching have been removed. The
shared algebraic assembly in DiagonalDirichletBridge receives energy proved
inside these endpoint theorems. No arithmetic readout is identified with the
native endpoint functions here.
-/

noncomputable section
namespace HilbertPolya.CompletedReadoutBridge

open Finset Matrix
open scoped ComplexOrder
open HilbertPolya.ResponseJet
open HilbertPolya.JointKernelCharacteristic
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirChannelMetric
open HilbertPolya.NativePersistentGram
open HilbertPolya.AntipodalMetricTransfer
open HilbertPolya.ConjugateAntipodalTransfer
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.DiagonalDirichletBridge
open HilbertPolya.BergmanMomentProduct
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.DualFaceBinomialBridge
open HilbertPolya.NoncompactChristoffelDarboux
open HilbertPolya.NoncompactSpectralResidues
open HilbertPolya.NoncompactMomentResolvent
open HilbertPolya.DeformedProjectorHardy

/-- For every degree `d : ℕ`, the composite noncompact response
`s ↦ projectorResponse (casimir s) d` is a `CompletedReadout`: it is invariant
under `s ↦ 1 - s` and equivariant under complex conjugation `s ↦ star s`. -/
theorem projectorResponse_casimir_is_completedReadout (d : ℕ) :
    CompletedReadout (fun s => projectorResponse (casimir s) d) where
  functional s := by
    rw [casimir_is_completedReadout.functional s]
  conjugate s := by
    rw [casimir_is_completedReadout.conjugate s, projectorResponse_conj]

/-- The rank-weighted moment sum `s ↦ projectorMomentSum N (projectorResponse (casimir s))`
is also a `CompletedReadout` for every truncation stage `N : ℕ`. -/
theorem projectorMomentSum_casimir_is_completedReadout (N : ℕ) :
    CompletedReadout
      (fun s => projectorMomentSum N (projectorResponse (casimir s))) where
  functional s := by
    rw [casimir_is_completedReadout.functional s]
  conjugate s := by
    rw [casimir_is_completedReadout.conjugate s]
    unfold projectorMomentSum
    rw [star_sum]
    apply sum_congr rfl
    intro d _
    rw [projectorResponse_conj, star_mul']
    simp

/-- The finite moment quotient obeys the same algebraic symmetries. The
statement uses Lean's total division convention and makes no claim of
holomorphic extension through its actual poles. -/
theorem momentQuotient_casimir_is_completedReadout (N : ℕ) :
    CompletedReadout (fun s => momentQuotient N (casimir s)) where
  functional s := by
    rw [casimir_is_completedReadout.functional s]
  conjugate s := by
    unfold momentQuotient
    rw [star_div₀,
      ← (projectorMomentSum_casimir_is_completedReadout N).conjugate s,
      ← (projectorResponse_casimir_is_completedReadout (N + 1)).conjugate s]

/-- Unified noncompact boundary-zero theorem with `hpos` eliminated:
At any root `projectorResponse (casimir s) (N + 1) = 0`, `AdmitsPositiveEnergy (casimir s)`
is derived internally from the Hardy inequality, yielding the full critical-line,
simple-zero, Gram-balance, and `responseHamiltonian` eigenjet conclusions without
any external positivity premise. -/
theorem spectral_zero_of_projectorResponse_zero
    (compact : Bool) (N : ℕ) (s : ℂ)
    (hzero : projectorResponse (casimir s) (N + 1) = 0) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 1 - s = star s ∧
      AdmitsPositiveEnergy (casimir s) ∧
      projectorResponse (casimir (1 - s)) (N + 1) = 0 ∧
      projectorResponse (casimir (star s)) (N + 1) = 0 ∧
      deriv (fun z : ℂ => projectorResponse (casimir z) (N + 1)) s ≠ 0 ∧
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ∧
      kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s := by
  obtain ⟨_, _, hpos, hbal, _, _⟩ :=
    critical_line_of_projectorResponse_zero compact N s hzero
  obtain ⟨hr, hi, href, hz_func, hz_conj, hjet_ne, hjet_eig⟩ :=
    spectral_zero_on_critical_line
      (projectorResponse_casimir_is_completedReadout (N + 1)) s hzero hpos
  exact ⟨hr, hi, href, hpos, hz_func, hz_conj,
    boundary_root_casimir_derivative_ne_zero N s hzero,
    hbal, hjet_ne, hjet_eig⟩

/-- The native endpoint cannot vanish at zero Casimir. -/
theorem mu_ne_zero_of_projectorResponse_zero (N : ℕ) (μ : ℂ)
    (hz : projectorResponse μ (N + 1) = 0) : μ ≠ 0 := by
  intro h0
  have hr := (negative_region_of_projectorResponse_zero N μ hz).2
  rw [h0] at hr
  norm_num at hr

/-- The native zero condition supplies every pole and threshold exclusion
needed by the four-channel transport; none is an additional premise. -/
theorem pole_and_threshold_free_of_projectorResponse_zero (N : ℕ) (s : ℂ)
    (hz : projectorResponse (casimir s) (N + 1) = 0) :
    casimir s ≠ 0 ∧ s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 1 / 2 := by
  obtain ⟨hsre, hsim, _, _, _, _⟩ :=
    critical_line_of_projectorResponse_zero true N s hz
  refine ⟨mu_ne_zero_of_projectorResponse_zero N (casimir s) hz, ?_, ?_, ?_⟩
  · intro h0
    rw [h0] at hsre
    norm_num at hsre
  · intro h1
    rw [h1] at hsre
    norm_num at hsre
  · intro hhalf
    rw [hhalf] at hsim
    norm_num at hsim

/-- Every native endpoint zero yields a unitary four-channel return with
fourth power equal to the identity. -/
theorem four_channel_of_projectorResponse_zero (N : ℕ) (s : ℂ)
    (hz : projectorResponse (casimir s) (N + 1) = 0) :
    casimirCycleMatrix s ^ 4 = 1 ∧
      (casimirCycleMatrix s).conjTranspose * casimirCycleMatrix s = 1 :=
  EndpointTransportSuppliers.four_channel_of_native_endpoint N s hz

/-- Complete finite endpoint certificate, extending the existing spectral
package with pole exclusions and unitary four-cycle closure while preserving
its reflection, conjugation, simplicity, Gram and eigenjet conclusions. -/
theorem spectral_certificate_of_projectorResponse_zero
    (compact : Bool) (N : ℕ) (s : ℂ)
    (hzero : projectorResponse (casimir s) (N + 1) = 0) :
    casimir s ≠ 0 ∧ s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧
      casimirCycleMatrix s ^ 4 = 1 ∧
      (casimirCycleMatrix s).conjTranspose * casimirCycleMatrix s = 1 ∧
      s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 1 - s = star s ∧
      AdmitsPositiveEnergy (casimir s) ∧
      projectorResponse (casimir (1 - s)) (N + 1) = 0 ∧
      projectorResponse (casimir (star s)) (N + 1) = 0 ∧
      deriv (fun z : ℂ => projectorResponse (casimir z) (N + 1)) s ≠ 0 ∧
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ∧
      kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s := by
  obtain ⟨hμ, hs0, hs1, hhalf⟩ :=
    pole_and_threshold_free_of_projectorResponse_zero N s hzero
  obtain ⟨hfour, hunitary⟩ := four_channel_of_projectorResponse_zero N s hzero
  exact ⟨hμ, hs0, hs1, hhalf, hfour, hunitary,
    spectral_zero_of_projectorResponse_zero compact N s hzero⟩

/-- The same `hpos`-free spectral zero theorem in terms of the binomial
transform of the compact Euler-type moment products `casimirMomentProduct`. -/
theorem spectral_zero_of_momentProduct_binomial_zero
    (compact : Bool) (N : ℕ) (s : ℂ)
    (hzero : 1 + ∑ k ∈ range (N + 1),
        (-1 : ℂ) ^ k * ((N + 1).choose (k + 1) : ℂ) *
          (casimir s / (((k : ℂ) + 1) * (k + 2) * (k + 3))) *
          casimirMomentProduct (casimir s) k = 0) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 1 - s = star s ∧
      AdmitsPositiveEnergy (casimir s) ∧
      deriv (fun z : ℂ => projectorResponse (casimir z) (N + 1)) s ≠ 0 ∧
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ∧
      kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s := by
  rw [← projectorResponse_succ_eq_momentProduct_sum] at hzero
  obtain ⟨hr, hi, href, hpos, _, _, hderiv, hbal, hjet_ne, hjet_eig⟩ :=
    spectral_zero_of_projectorResponse_zero compact N s hzero
  exact ⟨hr, hi, href, hpos, hderiv, hbal, hjet_ne, hjet_eig⟩

private theorem deformedPair_conj (a : ℕ → ℝ) (μ : ℂ) (d : ℕ) :
    deformedPair a (star μ) d = star (deformedPair a μ d) := by
  induction d with
  | zero => simp [deformedPair, Prod.star_def]
  | succ d ih =>
    simp only [deformedPair]
    rw [ih]
    simp [deformedStep, Prod.star_def]

/-- Real stiffness profiles preserve complex conjugation coefficientwise. -/
theorem deformedResponse_conj (a : ℕ → ℝ) (μ : ℂ) (d : ℕ) :
    deformedResponse a (star μ) d = star (deformedResponse a μ d) := by
  exact congrArg Prod.fst (deformedPair_conj a μ d)

/-- Reflection/conjugation of the deformed endpoint follows from the same
Casimir coordinate; it does not require the stiffness growth inequalities. -/
theorem deformedResponse_casimir_is_completedReadout (a : ℕ → ℝ) (d : ℕ) :
    CompletedReadout (fun z => deformedResponse a (casimir z) d) where
  functional z := by rw [casimir_is_completedReadout.functional z]
  conjugate z := by
    rw [casimir_is_completedReadout.conjugate z, deformedResponse_conj]

/-- A zero of a deformed endpoint in the specified Hardy growth class
supplies positive energy and the unitary four-channel certificate. The
growth conditions describe the deformation class, not a new DRK axiom. -/
theorem spectral_certificate_of_deformedResponse_zero
    (compact : Bool) (a : ℕ → ℝ) (ha0 : 1 < a 0)
    (hstep : ∀ d, 1 ≤ a (d + 1) - a d) (N : ℕ) (z : ℂ)
    (hz : deformedResponse a (casimir z) (N + 1) = 0) :
    z.re = 1 / 2 ∧ z.im ≠ 0 ∧ 1 - z = star z ∧
      AdmitsPositiveEnergy (casimir z) ∧
      deformedResponse a (casimir (1 - z)) (N + 1) = 0 ∧
      deformedResponse a (casimir (star z)) (N + 1) = 0 ∧
      casimirCycleMatrix z ^ 4 = 1 ∧
      (casimirCycleMatrix z).conjTranspose * casimirCycleMatrix z = 1 ∧
      nativePullbackGram compact z 2 2 = nativePullbackGram compact z 0 0 ∧
      kernelScaleJet z ≠ 0 ∧
      responseHamiltonian (kernelScaleJet z) = (z.im : ℂ) • kernelScaleJet z := by
  obtain ⟨hr, _, hpos, hbal, _, _⟩ :=
    critical_line_of_deformedResponse_zero compact a ha0 hstep N z hz
  obtain ⟨_, hi, href, hreflect, hconj, hjet, heigen⟩ :=
    spectral_zero_on_critical_line
      (deformedResponse_casimir_is_completedReadout a (N + 1)) z hz hpos
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hr
    norm_num at hr
  exact ⟨hr, hi, href, hpos, hreflect, hconj,
    casimirCycleMatrix_fourth_eq_one z hz0 hz1,
    (casimirCycleMatrix_unitary_iff_critical_line z hz0 hz1).mpr hr,
    hbal, hjet, heigen⟩

end HilbertPolya.CompletedReadoutBridge

