import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Complex Fourier modes of a finite orbit

Summing the Fourier coefficients over a full cycle of roots of unity
recovers the initial value multiplied by the length of the cycle.
-/

namespace CompactDualSpectrum.Plane

/-- All complex frequencies whose order divides n, for positive n. -/
noncomputable def modes (n : ℕ) : Finset ℂ := Polynomial.nthRootsFinset n 1

theorem mem_modes {n : ℕ} (hn : 0 < n) (x : ℂ) : x ∈ modes n ↔ x^n = 1 :=
  Polynomial.mem_nthRootsFinset hn 1

/-- Fourier inversion at index zero, with unnormalized coefficients. -/
theorem fourier_sum {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, (ζ^j)^i * f i) = n * f 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp
  · intro i hi hi0
    have hne := hζ.pow_ne_one_of_pos_of_lt hi0 (Finset.mem_range.mp hi)
    have hsum : (∑ j ∈ Finset.range n, (ζ^j)^i) = 0 := by
      calc
        _ = ∑ j ∈ Finset.range n, (ζ^i)^j :=
          Finset.sum_congr rfl fun j _ => pow_right_comm ζ j i
        _ = 0 := by
          rw [geom_sum_eq hne, pow_right_comm ζ i n, hζ.pow_eq_one, one_pow, sub_self, zero_div]
    rw [← Finset.sum_mul, hsum, zero_mul]

/-- Nonvanishing of the initial sample guarantees a nonzero Fourier coefficient. -/
theorem fourier_nonzero {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) (hf : f 0 ≠ 0) :
    ∃ r : ℂ, r^n = 1 ∧ (∑ i ∈ Finset.range n, r^i * f i) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  by_contra! h
  apply mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0) hf
  rw [← fourier_sum hn hζ f]
  refine Finset.sum_eq_zero fun j _ => h (ζ^j) ?_
  rw [pow_right_comm, hζ.pow_eq_one, one_pow]

#print axioms mem_modes
#print axioms fourier_sum
#print axioms fourier_nonzero

end CompactDualSpectrum.Plane
