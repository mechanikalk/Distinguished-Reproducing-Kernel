import HilbertPolya.DiagonalDirichletBridge
import HilbertPolya.DualFaceBinomialBridge
import HilbertPolya.NoncompactMomentResolvent
import HilbertPolya.SkewScaleQuadratic

/-!
Native completed-readout certificates and the existing spectral interfaces.

The native finite endpoint zero supplies positive-energy admission through the
proved Hardy bound. This module connects that certificate to reflection,
conjugation, the formal response eigenjet, simple roots, and four-marker balance.
Endpoint vanishing also excludes the zero Casimir, poles and threshold, and
supplies unitary four-channel transport with fourth power equal to identity.
The moment and quotient also satisfy the reflection/conjugation predicate;
these symmetries alone do not assert energy admission at their zeros.

The general completed-readout wrappers retain their explicit balanced-defect
or positive-metric skew-matching inputs. They derive energy from those inputs,
not from a scalar zero or the completed-readout symmetries alone. No arithmetic
readout is identified with the native endpoint functions here.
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
open HilbertPolya.SkewScaleQuadratic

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
      (casimirCycleMatrix s).conjTranspose * casimirCycleMatrix s = 1 := by
  obtain ⟨_, hs0, hs1, _⟩ :=
    pole_and_threshold_free_of_projectorResponse_zero N s hz
  have hr := (critical_line_of_projectorResponse_zero true N s hz).1
  exact ⟨casimirCycleMatrix_fourth_eq_one s hs0 hs1,
    (casimirCycleMatrix_unitary_iff_critical_line s hs0 hs1).mpr hr⟩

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

/-- The explicit conjugate-balanced defect data supply the energy certificate:
if `Xi` is a `CompletedReadout` and `R * J - J * casimirCycleMatrix s = Xi s • E`
for a conjugate-antipodal balanced frame `J`, then `Xi s = 0` (away from the
poles `0, 1` and threshold `1/2`) internally supplies four-channel unitarity
and `AdmitsPositiveEnergy (casimir s)`. -/
theorem spectral_zero_of_conjugate_balanced_defect {Xi : ℂ → ℂ}
    (hXi : CompletedReadout Xi)
    (G R J E : Matrix (Fin 4) (Fin 4) ℂ)
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hthreshold : s ≠ 1 / 2)
    (hHerm : G.IsHermitian)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hreal : conjMatrix G = G)
    (hJ : antipodalSwap * conjMatrix J = J * antipodalSwap)
    (hweight : (J.conjTranspose * G * J) 0 0 ≠ 0)
    (hR : R.conjTranspose * G * R = G)
    (hdefect : R * J - J * casimirCycleMatrix s = Xi s • E)
    (hzero : Xi s = 0) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 1 - s = star s ∧ Xi (1 - s) = 0 ∧
      Xi (star s) = 0 ∧ kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s := by
  have hmetric : (casimirCycleMatrix s).conjTranspose * casimirCycleMatrix s = 1 :=
    unitary_of_conjugate_balanced_zero_defect G R J E
      (casimirChannel s) (casimirReciprocalChannel s) (Xi s)
      hHerm hG hreal hJ hweight hR hdefect hzero
  exact spectral_zero_of_four_channel_metric hXi s hzero hs0 hs1 hthreshold hmetric

/-- The explicit positive metric, skew-adjointness and weak-match data supply
the energy certificate: if `Xi` is a `CompletedReadout` and at `Xi s = 0` the Casimir parameter `casimir s`
weakly matches a non-stationary vector `v` (`D.mulVec v ≠ 0`) of a `G`-skew-adjoint
scale generator `D`, then `AdmitsPositiveEnergy (casimir s)` is derived internally
and `s` lies strictly on the critical line with real eigenmode `s.im`. -/
theorem spectral_zero_of_skew_weak_match
    {n : Type*} [Fintype n] [DecidableEq n] {Xi : ℂ → ℂ}
    (compact : Bool) (hXi : CompletedReadout Xi)
    (G D : Matrix n n ℂ) (hG : G.PosDef)
    (hskew : D.conjTranspose * G = -(G * D))
    (s : ℂ) (v : n → ℂ) (hDv : D.mulVec v ≠ 0)
    (hzero : Xi s = 0)
    (hmatch : skewWeakResidual G D (casimir s) v = 0) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 1 - s = star s ∧ Xi (1 - s) = 0 ∧
      Xi (star s) = 0 ∧
      AdmitsPositiveEnergy (casimir s) ∧
      nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 ∧
      kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s := by
  obtain ⟨hpos, _, _, hbal, _, _⟩ :=
    critical_line_and_frame_balance_of_skew_weak_match compact G D hG hskew s v hDv hmatch
  obtain ⟨hr, hi, href, hz1, hz2, hjet_ne, hjet_eig⟩ :=
    spectral_zero_on_critical_line hXi s hzero hpos
  exact ⟨hr, hi, href, hz1, hz2, hpos, hbal, hjet_ne, hjet_eig⟩

end HilbertPolya.CompletedReadoutBridge

