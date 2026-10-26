import HilbertPolya.CriticalLineEnergyNecessity
import HilbertPolya.DualFaceScaleIdentification
import HilbertPolya.PacketGramEnergy
import HilbertPolya.CasimirChannelMetric
import Mathlib.Algebra.BigOperators.Intervals

/-!
Exact finite dyadic identities for the existing diagonal number readout.
The positive-real complex-power scaling laws are proved here, rather than
assumed. The final energy implication is explicitly conditional: vanishing
and reflection/conjugation of a scalar readout do not supply band admission.
The compact graph identification covers four radial modes; it does not
identify every diagonal section mode with that finite compact carrier.

Adapted from the user's supplied DiagonalDirichletBridge module. No new
reproductive requirement or arithmetic-zero admission assumption is asserted.
-/

noncomputable section
namespace HilbertPolya.DiagonalDirichletBridge
open Finset
open HilbertPolya.ReturnDilationCompatibility
open HilbertPolya.ShiftedNumberMatching
open HilbertPolya.ResponseJet
open HilbertPolya.JointKernelCharacteristic
open HilbertPolya.CriticalLineEnergyNecessity

/-- The diagonal shifted-number eigenvalue is `(2 * m + 1) / 2`. -/
theorem diagonal_numberValue (m : ℕ) :
    numberValue (m, m) = ((2 * m + 1 : ℕ) : ℂ) / 2 := by
  unfold numberValue
  push_cast
  ring

/-- The complex-power readout on a diagonal basis mode `basis m m`. -/
theorem numberReadout_diagonal_basis (s : ℂ) (m : ℕ) :
    numberReadout s (basis m m) = (numberValue (m, m)) ^ (-s) • basis m m := by
  simp [numberReadout, basis, Finsupp.linearCombination_single]

/-- Combining the quarter return with the complex-power number readout on a
diagonal mode produces the alternating signed weight `(-1)^m * (m + 1/2)^(-s)`
corresponding to the Dirichlet beta series. -/
theorem return_numberReadout_diagonal_basis (s : ℂ) (m : ℕ) :
    returnMap (numberReadout s (basis m m)) =
      ((-1 : ℂ) ^ m * (numberValue (m, m)) ^ (-s)) • basis m m := by
  rw [numberReadout_diagonal_basis, map_smul, (diagonal_mode m).1, smul_smul, mul_comm]

/-- Finite trace of the diagonal shifted-number readout over the first `d` modes. -/
def diagonalReadoutSum (d : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ range d, (numberValue (m, m)) ^ (-s)

/-- Finite alternating trace of the quarter-returned diagonal readout over the
first `d` modes. -/
def diagonalReturnReadoutSum (d : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ range d, (-1 : ℂ) ^ m * (numberValue (m, m)) ^ (-s)

/-- General 1-indexed partial sum `∑_{n=1}^N f(n)`. -/
def dirichletPartial (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ range N, f (n + 1)

/-- General odd partial sum `∑_{m=0}^{d-1} f(2m + 1)`. -/
def oddDirichletPartial (f : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ m ∈ range d, f (2 * m + 1)

/-- General even partial sum `∑_{m=1}^d f(2m)`. -/
def evenDirichletPartial (f : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ m ∈ range d, f (2 * (m + 1))

/-- Exact finite parity decomposition: the first `2d` positive integer terms
equal the first `d` odd terms plus the first `d` even terms. -/
theorem dirichletPartial_two_mul_split (f : ℕ → ℂ) (d : ℕ) :
    dirichletPartial f (2 * d) =
      oddDirichletPartial f d + evenDirichletPartial f d := by
  induction d with
  | zero =>
    simp [dirichletPartial, oddDirichletPartial, evenDirichletPartial]
  | succ d ih =>
    have h2 : 2 * (d + 1) = 2 * d + 1 + 1 := by omega
    rw [dirichletPartial, h2, sum_range_succ, sum_range_succ]
    change dirichletPartial f (2 * d) + f (2 * d + 1) + f (2 * (d + 1)) = _
    rw [ih]
    simp only [oddDirichletPartial, evenDirichletPartial, sum_range_succ]
    ring

/-- For any function satisfying the dyadic scaling law `f(2k) = f(2) * f(k)` on
positive integers, the even partial sum factors as `f(2) * dirichletPartial f d`. -/
theorem evenDirichletPartial_of_dyadic (f : ℕ → ℂ)
    (h2 : ∀ k : ℕ, f (2 * (k + 1)) = f 2 * f (k + 1)) (d : ℕ) :
    evenDirichletPartial f d = f 2 * dirichletPartial f d := by
  unfold evenDirichletPartial dirichletPartial
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  exact h2 m

/-- Exact finite-stage `(1 - 2^(-s))` sieve identity: subtracting the dyadic
even sum from the `2d`-term sum leaves the `d`-term odd sum, which are the
exact numerators `2*m + 1` of the diagonal shifted-number modes. -/
theorem dyadic_sieve_finite_identity (f : ℕ → ℂ)
    (h2 : ∀ k : ℕ, f (2 * (k + 1)) = f 2 * f (k + 1)) (d : ℕ) :
    dirichletPartial f (2 * d) - f 2 * dirichletPartial f d =
      oddDirichletPartial f d := by
  rw [dirichletPartial_two_mul_split, evenDirichletPartial_of_dyadic f h2]
  ring

/-- The inverse dyadic factors cancel for every complex exponent. -/
theorem dyadic_factors_cancel (s : ℂ) : (2 : ℂ)^s * (2 : ℂ)^(-s) = 1 := by
  rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  simp

/-- All bases are positive real, so no complex logarithm branch ambiguity occurs. -/
theorem half_cpow_neg (s : ℂ) : (1/2 : ℂ)^(-s) = (2 : ℂ)^s := by
  have h := Complex.mul_cpow_ofReal_nonneg
    (a := 2) (b := 1/2) (by norm_num) (by norm_num) (-s)
  norm_num at h
  calc
    (1/2 : ℂ)^(-s) = ((2 : ℂ)^s * (2 : ℂ)^(-s)) * (1/2 : ℂ)^(-s) := by
      rw [dyadic_factors_cancel, one_mul]
    _ = (2 : ℂ)^s * ((2 : ℂ)^(-s) * (1/2 : ℂ)^(-s)) := by ring
    _ = (2 : ℂ)^s := by rw [← h]; ring

/-- Directly calculated dyadic scaling for the actual number weights. -/
theorem diagonal_weight_odd (s : ℂ) (m : ℕ) :
    (numberValue (m,m))^(-s) = (2 : ℂ)^s * ((2*m+1 : ℕ) : ℂ)^(-s) := by
  rw [diagonal_numberValue]
  have h := Complex.mul_cpow_ofReal_nonneg
    (a := 1/2) (b := (2*m+1 : ℕ)) (by norm_num) (by positivity) (-s)
  push_cast at h
  rw [show (((2*m+1 : ℕ) : ℂ) / 2) =
      (1/2 : ℂ) * ((2*m+1 : ℕ) : ℂ) by ring]
  push_cast
  rw [h, half_cpow_neg]

/-- Positive integer terms have exactly the dyadic scaling required by the sieve. -/
theorem integer_weight_dyadic (s : ℂ) (k : ℕ) :
    ((2*(k+1) : ℕ) : ℂ)^(-s) = (2 : ℂ)^(-s) * ((k+1 : ℕ) : ℂ)^(-s) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    Complex.natCast_mul_natCast_cpow 2 (k+1) (-s)

theorem diagonalReadoutSum_eq_odd (d : ℕ) (s : ℂ) :
    diagonalReadoutSum d s =
      (2 : ℂ)^s * oddDirichletPartial (fun n => (n : ℂ)^(-s)) d := by
  simp only [diagonalReadoutSum, diagonal_weight_odd, oddDirichletPartial, mul_sum]

theorem diagonalReturnReadoutSum_eq_beta_partial (d : ℕ) (s : ℂ) :
    diagonalReturnReadoutSum d s =
      (2 : ℂ)^s * ∑ m ∈ range d, (-1 : ℂ)^m * ((2*m+1 : ℕ) : ℂ)^(-s) := by
  simp only [diagonalReturnReadoutSum, diagonal_weight_odd, mul_sum]
  apply sum_congr rfl
  intro m _
  ring

/-- The exact finite Dirichlet identity has no scaling or convergence premise. -/
theorem dyadic_dirichlet_identity (d : ℕ) (s : ℂ) :
    dirichletPartial (fun n => (n : ℂ)^(-s)) (2*d) -
      (2 : ℂ)^(-s) * dirichletPartial (fun n => (n : ℂ)^(-s)) d =
      (2 : ℂ)^(-s) * diagonalReadoutSum d s := by
  have hs := dyadic_sieve_finite_identity
    (fun n => (n : ℂ)^(-s)) (integer_weight_dyadic s) d
  rw [diagonalReadoutSum_eq_odd]
  have hc : (2 : ℂ)^(-s) * (2 : ℂ)^s = 1 := by
    rw [mul_comm, dyadic_factors_cancel]
  simpa only [mul_assoc, ← mul_assoc, hc, one_mul] using hs

/-- Equivalent finite diagonal trace formula, with the actual dyadic multiplier. -/
theorem diagonalReadoutSum_eq_dyadic_sieve (d : ℕ) (s : ℂ) :
    diagonalReadoutSum d s =
      (2 : ℂ)^s * dirichletPartial (fun n => (n : ℂ)^(-s)) (2*d) -
        dirichletPartial (fun n => (n : ℂ)^(-s)) d := by
  have h := congrArg (fun z : ℂ => (2 : ℂ)^s * z) (dyadic_dirichlet_identity d s)
  simpa only [mul_sub, ← mul_assoc, dyadic_factors_cancel, one_mul] using h.symm

/-- Exact overlap with the finite compact graph: total degree is `2*m`,
so the cubic carrier covers only `m = 0, 1`. Its response label is `m+1`,
while the exponent in the preceding readouts remains arbitrary. -/
theorem compact_diagonal_graph (m : ℕ) (hm : 2*m < 4) :
    DualFaceScaleIdentification.compactRateValue ⟨2*m, hm⟩ = numberValue (m,m) ∧
    DualFaceScaleIdentification.compactResponseGraph
      (DualFaceScaleIdentification.radialEigenColumn ⟨2*m, hm⟩) =
        kernelScaleJet ((m : ℂ) + 1) := by
  constructor
  · simp only [DualFaceScaleIdentification.compactRateValue, numberValue,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  · rw [DualFaceScaleIdentification.compactGraph_eq_kernelScaleJet]
    congr 1
    simp only [DualFaceScaleIdentification.compactResponseLabel,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- Reflection and conjugation symmetries only; no spectral realization is part
of this predicate. In particular, this does not assert completion of a zeta function. -/
structure CompletedReadout (Xi : ℂ → ℂ) : Prop where
  functional : ∀ s : ℂ, Xi (1 - s) = Xi s
  conjugate : ∀ s : ℂ, Xi (star s) = star (Xi s)

theorem casimir_is_completedReadout : CompletedReadout casimir where
  functional s := by dsimp [casimir]; ring
  conjugate s := by norm_num [casimir, Complex.star_def]

theorem reflection_eq_star_iff_critical_line (s : ℂ) :
    1 - s = star s ↔ s.re = 1/2 := by
  rw [Complex.ext_iff]
  simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re,
    Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, and_true]
  constructor <;> intro h <;> linarith

/-- Energy admission alone supplies the critical-line and eigenvalue conclusions.
The nonzero eigenjet is included explicitly rather than only mentioned in prose. -/
theorem admitted_response_real_eigenmode (s : ℂ)
    (hpos : AdmitsPositiveEnergy (casimir s)) :
    s.re = 1/2 ∧ s.im ≠ 0 ∧ 1-s = star s ∧ kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s := by
  obtain ⟨hr, hi⟩ := (positive_energy_iff_critical_line s).mp hpos
  refine ⟨hr, hi, (reflection_eq_star_iff_critical_line s).mpr hr, ?_, ?_⟩
  · intro h
    exact radialResponse_ne_zero s (congrArg Prod.fst h)
  · rw [responseHamiltonian_eigen]
    have hs : s - 1/2 = (s.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hr]
    rw [hs]
    congr 1
    ring_nf
    simp [Complex.I_sq]

/-- Conditional packaging of a scalar zero and an admitted response. The
energy input remains explicit; it is not derived from `Xi s = 0`. -/
theorem spectral_zero_on_critical_line {Xi : ℂ → ℂ}
    (hXi : CompletedReadout Xi) (s : ℂ) (hzero : Xi s = 0)
    (hpos : AdmitsPositiveEnergy (casimir s)) :
    s.re = 1/2 ∧ s.im ≠ 0 ∧ 1-s = star s ∧ Xi (1-s) = 0 ∧
      Xi (star s) = 0 ∧ kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s := by
  obtain ⟨hr, hi, href, hn, he⟩ := admitted_response_real_eigenmode s hpos
  refine ⟨hr, hi, href, ?_, ?_, hn, he⟩
  · rw [hXi.functional, hzero]
  · rw [hXi.conjugate, hzero, star_zero]

/-- Packet Gram positivity is calculated from the kernel; the required
adjointness of this response Hamiltonian remains the exact transport input. -/
theorem spectral_zero_of_native_packet_gram {Xi : ℂ → ℂ}
    (hXi : CompletedReadout Xi) (s : ℂ) (hzero : Xi s = 0)
    (hadj : (generalHamiltonian (casimir s)).conjTranspose *
        PacketGramEnergy.nativePacketGram =
      PacketGramEnergy.nativePacketGram * generalHamiltonian (casimir s)) :
    s.re = 1/2 ∧ s.im ≠ 0 ∧ 1-s = star s ∧ Xi (1-s) = 0 ∧
      Xi (star s) = 0 ∧ kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s :=
  spectral_zero_on_critical_line hXi s hzero
    (PacketGramEnergy.positive_energy_of_native_packet_gram_adjoint s hadj)

/-- This interface takes standard-metric preservation of the specified
Casimir-ratio cycle instead of a separately supplied energy certificate. -/
theorem spectral_zero_of_four_channel_metric {Xi : ℂ → ℂ}
    (hXi : CompletedReadout Xi) (s : ℂ) (hzero : Xi s = 0)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hthreshold : s ≠ 1/2)
    (hmetric : (CasimirChannelMetric.casimirCycleMatrix s).conjTranspose *
      CasimirChannelMetric.casimirCycleMatrix s = 1) :
    s.re = 1/2 ∧ s.im ≠ 0 ∧ 1-s = star s ∧ Xi (1-s) = 0 ∧
      Xi (star s) = 0 ∧ kernelScaleJet s ≠ 0 ∧
      responseHamiltonian (kernelScaleJet s) = (s.im : ℂ) • kernelScaleJet s :=
  spectral_zero_on_critical_line hXi s hzero
    (CasimirChannelMetric.positive_energy_of_four_channel_metric
      s hs0 hs1 hthreshold hmetric)

end HilbertPolya.DiagonalDirichletBridge
