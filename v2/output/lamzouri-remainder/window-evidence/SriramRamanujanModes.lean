import RamifiedGaussianWindow
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction zeta Moebius

namespace CompactDualSpectrum

/-- The first discrete Fourier coefficient of the coprimality indicator modulo n. -/
def coprimalityFirstMode : ArithmeticFunction ℂ :=
  ⟨fun n ↦ ∑ k ∈ (range n).filter (fun k ↦ k.Coprime n),
    Complex.exp (2 * Real.pi * Complex.I / n) ^ k, by simp⟩

theorem coprimalityFirstMode_eq_sum_primitiveRoots (n : ℕ) :
    coprimalityFirstMode n = ∑ z ∈ primitiveRoots n ℂ, z := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  letI : NeZero n := ⟨hn.ne'⟩
  let e := Complex.exp (2 * Real.pi * Complex.I / n)
  have he : IsPrimitiveRoot e n := Complex.isPrimitiveRoot_exp n hn.ne'
  change (∑ k ∈ (range n).filter (fun k ↦ k.Coprime n), e ^ k) = _
  apply sum_bij (fun k _ ↦ e ^ k)
  · intro k hk
    exact (mem_primitiveRoots hn).2 (he.pow_of_coprime k (mem_filter.mp hk).2)
  · intro i hi j hj hij
    exact he.pow_inj (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) hij
  · intro z hz
    obtain ⟨k, hk, hc, heq⟩ := he.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hn).mp hz)
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, hc⟩, heq⟩
  · intros
    rfl

private theorem coprimalityFirstMode_mul_zeta :
    coprimalityFirstMode * (ζ : ArithmeticFunction ℂ) = 1 := by
  classical
  ext n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  letI : NeZero n := ⟨hn.ne'⟩
  rw [coe_mul_zeta_apply]
  simp_rw [coprimalityFirstMode_eq_sum_primitiveRoots]
  have hd : (n.divisors : Set ℕ).PairwiseDisjoint (fun k ↦ primitiveRoots k ℂ) :=
    fun _ _ _ _ h ↦ IsPrimitiveRoot.disjoint h
  rw [← sum_biUnion hd, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  by_cases hn1 : n = 1
  · subst n
    rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    simp [IsPrimitiveRoot.primitiveRoots_one]
  let e := Complex.exp (2 * Real.pi * Complex.I / n)
  have he : IsPrimitiveRoot e n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hs : (∑ k ∈ range n, e ^ k) = ∑ w ∈ Polynomial.nthRootsFinset n (1 : ℂ), w := by
    apply sum_bij (fun k _ ↦ e ^ k)
    · intro k _
      exact (Polynomial.mem_nthRootsFinset hn 1).mpr (by rw [pow_right_comm, he.pow_eq_one, one_pow])
    · intro i hi j hj hij
      exact he.pow_inj (mem_range.mp hi) (mem_range.mp hj) hij
    · intro z hz
      obtain ⟨k, hk, heq⟩ := he.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hn 1).mp hz)
      exact ⟨k, mem_range.mpr hk, heq⟩
    · intros
      rfl
  rw [←hs, he.geom_sum_eq_zero (by omega), one_apply_ne hn1]

/-- Möbius inversion of the complete geometric sums recovers the first mode. -/
theorem coprimalityFirstMode_eq_moebius : coprimalityFirstMode = (μ : ArithmeticFunction ℂ) := by
  calc
    coprimalityFirstMode = coprimalityFirstMode * ((ζ : ArithmeticFunction ℂ) * μ) := by
      rw [coe_zeta_mul_coe_moebius, mul_one]
    _ = (μ : ArithmeticFunction ℂ) := by rw [← mul_assoc, coprimalityFirstMode_mul_zeta, one_mul]

/-- The actual inverse Gaussian coefficient is the character-weighted product
of the two first Fourier modes summed over all ordered factor pairs. -/
theorem gaussianInverseCoeff_eq_firstMode_sum (n : ℕ) :
    (gaussianInverseCoeff n : ℂ) =
      ∑ p ∈ n.divisorsAntidiagonal,
        (ZMod.χ₄ p.2 : ℂ) * coprimalityFirstMode p.1 * coprimalityFirstMode p.2 := by
  rw [coprimalityFirstMode_eq_moebius]
  simp only [gaussianInverseCoeff, mul_apply, pmul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, intCoe_apply, gaussianCharCoeff]
  apply sum_congr rfl
  intro p _
  change ((μ p.1 : ℝ) : ℂ) * ((((ZMod.χ₄ p.2 : ℤ) : ℝ) : ℂ) * ((μ p.2 : ℝ) : ℂ)) = _
  push_cast
  ring

/-- At a finite cutoff, the dyadic difference of the Gaussian Mangoldt sums is
the weighted parity profile of the two coprimality modes. The hypothesis on
the weight removes the single ramified correction at norm two. -/
theorem gaussian_dyadic_range_eq_firstMode_sum (N : ℕ) (W : ℕ → ℝ) (h2 : W 2 = 0) :
    let c := fun n : ℕ ↦ (1 + (ZMod.χ₄ n : ℝ)) * vonMangoldt n
    ((2 * (∑ m ∈ range N, c m * W (2*m)) - ∑ n ∈ range (2*N), c n * W n : ℝ) : ℂ) =
      ∑ n ∈ range (2*N), (∑ dt ∈ n.divisorsAntidiagonal,
        (∑ uv ∈ dt.1.divisorsAntidiagonal, (ZMod.χ₄ uv.2 : ℂ) *
          coprimalityFirstMode uv.1 * coprimalityFirstMode uv.2) *
        (gaussianParityLog dt.2 : ℂ)) * (W n : ℂ) := by
  dsimp only
  rw [← gaussian_parity_weighted_dyadic_range N W h2]
  simp only [mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, gaussianInverseCoeff_eq_firstMode_sum]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.coprimalityFirstMode_eq_sum_primitiveRoots
#print axioms CompactDualSpectrum.coprimalityFirstMode_eq_moebius
#print axioms CompactDualSpectrum.gaussianInverseCoeff_eq_firstMode_sum
#print axioms CompactDualSpectrum.gaussian_dyadic_range_eq_firstMode_sum
