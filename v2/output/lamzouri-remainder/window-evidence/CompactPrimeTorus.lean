import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

noncomputable section
open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace CompactDualSpectrum.PrimeTorus

def splitPrimes (N : ℕ) := (Ioc 0 N).filter fun p ↦ p.Prime ∧ p % 4 = 1

/-- A homogeneous polynomial on three coordinates. Its degree is a multiple of
three, so it is a section of the compact tower in the paper. -/
def sectionValue (N : ℕ) (a : ℕ → ℝ) (u v w : ℂ) : ℂ :=
  ∑ p ∈ splitPrimes N, (a p : ℂ) * u^(3*N-p) * (v + I*w)^p

theorem section_homogeneous (N : ℕ) (a : ℕ → ℝ) (z u v w : ℂ) :
    sectionValue N a (z*u) (z*v) (z*w) = z^(3*N) * sectionValue N a u v w := by
  simp only [sectionValue, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hpN := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hpow : z^(3*N-p) * z^p = z^(3*N) := by rw [← pow_add]; congr 1; omega
  rw [show z*v+I*(z*w) = z*(v+I*w) by ring, mul_pow, mul_pow, ← hpow]
  ring

theorem section_quarter (N : ℕ) (a : ℕ → ℝ) (u v w : ℂ) :
    sectionValue N a u (-w) v = I * sectionValue N a u v w := by
  simp only [sectionValue, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hmod := (mem_filter.mp hp).2.2
  have h4 : I ^ 4 = 1 := by norm_num [show 4=2*2 by decide, pow_mul, I_sq]
  have hip : I^p = I := by
    calc
      I^p = I^(4*(p/4)+1) := by congr 1; omega
      _ = I := by rw [pow_add, pow_mul, h4, one_pow, one_mul, pow_one]
  rw [show -w+I*v = I*(v+I*w) by linear_combination (-w)*I_sq, mul_pow, hip]
  ring

def circlePacket (N : ℕ) (a : ℕ → ℝ) : C(AddCircle (1:ℝ), ℂ) :=
  ∑ p ∈ splitPrimes N, (a p : ℂ) • fourier (p : ℤ)

private theorem fourier_nat (p : ℕ) (t : AddCircle (1 : ℝ)) :
    fourier (p : ℤ) t = (fourier 1 t)^p := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

theorem restricted_section (N : ℕ) (a : ℕ → ℝ) (t : AddCircle (1:ℝ)) :
    sectionValue N a 1 (fourier 1 t) 0 = circlePacket N a t := by
  simp [sectionValue, circlePacket, ContinuousMap.sum_apply, -fourier_apply, fourier_nat]

theorem identity_value (N : ℕ) (a : ℕ → ℝ) :
    circlePacket N a 0 = ((∑ p ∈ splitPrimes N, a p : ℝ) : ℂ) := by
  rw [← restricted_section]; simp [sectionValue]

def primeWeight (W : ℝ → ℝ) (x : ℝ) (p : ℕ) : ℝ :=
  2 * Real.log p * (2 * W (p/x) - W (p/(2*x)))

def primeSum (N : ℕ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ splitPrimes N, 2 * Real.log p * W (p/x)

theorem identity_dyadic (N : ℕ) (W : ℝ → ℝ) (x : ℝ) :
    circlePacket N (primeWeight W x) 0 =
      ((2 * primeSum N W x - primeSum N W (2*x) : ℝ) : ℂ) := by
  rw [identity_value]
  congr 1
  simp only [primeSum, primeWeight, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ ↦ by ring)

theorem haar_parseval (N : ℕ) (a : ℕ → ℝ) :
    ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (circlePacket N a)‖^2 =
      ∑ p ∈ splitPrimes N, (a p)^2 := by
  have ho := (orthonormal_fourier (T := (1:ℝ))).comp (fun p : ℕ ↦ (p : ℤ)) Nat.cast_injective
  have h := ho.inner_sum (fun p ↦ (a p : ℂ)) (fun p ↦ (a p : ℂ)) (splitPrimes N)
  rw [inner_self_eq_norm_sq_to_K] at h
  change ((‖∑ p ∈ splitPrimes N, (a p : ℂ) • fourierLp (T := (1:ℝ)) 2 (p : ℤ)‖ : ℝ) : ℂ)^2
    = _ at h
  simp only [circlePacket, map_sum, map_smul]
  apply Complex.ofReal_injective
  push_cast
  simpa only [fourierLp, Complex.conj_ofReal, pow_two] using h

/-- The finite cutoff can cover both rescaled windows. A bound B on W
gives a square-root-times-log upper bound in Haar root mean square. -/
theorem dyadic_haar_energy (N : ℕ) (W : ℝ → ℝ) (x B : ℝ)
    (hW : ∀ y, |W y| ≤ B) :
    ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (circlePacket N (primeWeight W x))‖^2
      ≤ 36 * B^2 * Real.log N * (Real.log 4 * N) := by
  rw [haar_parseval]
  have hθ : ∑ p ∈ splitPrimes N, Real.log p ≤ Chebyshev.theta N := by
    simp only [Chebyshev.theta, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  calc
    _ ≤ ∑ p ∈ splitPrimes N, (36 * B^2 * Real.log N) * Real.log p := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_filter.mp hp).2.1
      have hpl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
      have hpN : Real.log p ≤ Real.log N := Real.log_le_log (by exact_mod_cast hp'.pos)
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2)
      have hb₁ := abs_le.mp (hW (p / x))
      have hb₂ := abs_le.mp (hW (p / (2*x)))
      have hdiff : |2*W (p/x)-W (p/(2*x))| ≤ 3*B := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq := sq_le_sq' (abs_le.mp hdiff).1 (abs_le.mp hdiff).2
      have hlog : Real.log p ^2 ≤ Real.log N * Real.log p := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right hpN hpl
      calc
        _ = 4 * (Real.log p)^2 * (2*W (p/x)-W (p/(2*x)))^2 := by unfold primeWeight; ring
        _ ≤ 4 * (Real.log p)^2 * (3*B)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 36 * B^2 * (Real.log p)^2 := by ring
        _ ≤ 36 * B^2 * (Real.log N * Real.log p) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
    _ = (36 * B^2 * Real.log N) * ∑ p ∈ splitPrimes N, Real.log p := by rw [mul_sum]
    _ ≤ _ := by
      have hlogN := Real.log_natCast_nonneg N
      exact mul_le_mul_of_nonneg_left (hθ.trans (Chebyshev.theta_le_log4_mul_x (by positivity))) (by positivity)

/-- Point evaluation on these same quarter-equivariant prime modes can cost
the full square root of their number relative to Haar root mean square. -/
theorem identity_sq_for_flat_coefficients (N : ℕ) :
    ‖circlePacket N (fun _ ↦ 1) 0‖ ^ 2 = (splitPrimes N).card *
       ‖ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (circlePacket N (fun _ ↦ 1))‖ ^ 2 := by
  rw [haar_parseval, identity_value]
  simp [pow_two]

end CompactDualSpectrum.PrimeTorus
#print axioms CompactDualSpectrum.PrimeTorus.section_homogeneous
#print axioms CompactDualSpectrum.PrimeTorus.section_quarter
#print axioms CompactDualSpectrum.PrimeTorus.restricted_section
#print axioms CompactDualSpectrum.PrimeTorus.identity_dyadic
#print axioms CompactDualSpectrum.PrimeTorus.haar_parseval
#print axioms CompactDualSpectrum.PrimeTorus.dyadic_haar_energy
#print axioms CompactDualSpectrum.PrimeTorus.identity_sq_for_flat_coefficients
