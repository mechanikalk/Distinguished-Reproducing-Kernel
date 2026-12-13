import PrimeThreeExample
import PrimeDirectHarmonics
import Mathlib.Tactic.LinearCombination

/-!
# Three complex Fourier coordinates

Apply the unnormalized length-three Fourier transform to the rational
readings at a point. All outputs have exact two-rational representations
in the basis 1, ω of the third cyclotomic field. The transform is invertible,
so a spanning set remains a spanning set after this change of coordinates.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Direct

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

noncomputable def ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(3 : ℕ))

theorem omega_primitive : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)

theorem omega_sum : 1 + ω + ω^2 = 0 := by
  simpa [Finset.sum_range_succ] using omega_primitive.geom_sum_eq_zero (by decide)

theorem omega_mem : ω ∈ H := H_odd_root (by decide : Odd 3) omega_primitive.pow_eq_one

/-- Fourier rows indexed by frequencies zero, one and two. -/
noncomputable def fourier : Module.End ℂ (Fin 3 → ℂ) where
  toFun x := ![x 0 + x 1 + x 2, x 0 + ω * x 1 + ω^2 * x 2, x 0 + ω^2 * x 1 + ω * x 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring

private theorem last {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-- Two transforms multiply by three and exchange the two nonconstant modes. -/
theorem fourier_twice (x : Fin 3 → ℂ) :
    fourier (fourier x) = ![3 * x 0, 3 * x 2, 3 * x 1] := by
  funext i
  fin_cases i <;> simp [fourier, last]
  · linear_combination (x 1 + x 2) * omega_sum
  · linear_combination (x 0 + (ω^2 - ω + 1) * x 1 + 2 * (ω - 1) * x 2) * omega_sum
  · linear_combination (x 0 + (ω^2 - ω + 1) * x 2 + 2 * (ω - 1) * x 1) * omega_sum

theorem fourier_injective : Function.Injective fourier := by
  intro x y h
  have hh := congrArg fourier h
  rw [fourier_twice, fourier_twice] at hh
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  funext i
  fin_cases i
  · exact mul_left_cancel₀ h3 (congrFun hh 0)
  · exact mul_left_cancel₀ h3 (congrFun hh 2)
  · exact mul_left_cancel₀ h3 (congrFun hh 1)

noncomputable def complexVector (P : P256.E.Point) : Fin 3 → ℂ := fourier (vector P)

theorem complex_injective : Function.Injective complexVector :=
  fourier_injective.comp vector_injective

theorem complex_zero : complexVector 0 = 0 := by rw [complexVector, vector_zero, map_zero]

theorem complex_independent : LinearIndependent ℂ (complexVector ∘ witnesses) :=
  independent.map' fourier (LinearMap.ker_eq_bot.mpr fourier_injective)

theorem complex_spans : Submodule.span ℂ (Set.range complexVector) = ⊤ := by
  have h := complex_independent.span_eq_top_of_card_eq_finrank (by simp)
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨witnesses i, rfl⟩

/-- Executable exact coefficients. Each pair (r, s) represents r + sω. -/
def complexPairs (p : Input) : Fin 3 → ℚ × ℚ :=
  let (a, b, c) := coordinates p
  ![(a + b + c, 0), (a - c, b - c), (a - b, c - b)]

theorem complex_exact (P : P256.E.Point) (j : Fin 3) :
    complexVector P j = ((complexPairs (raw P) j).1 : ℂ) +
      ((complexPairs (raw P) j).2 : ℂ) * ω := by
  generalize hx : coordinates (raw P) = q
  obtain ⟨a, b, c⟩ := q
  fin_cases j <;> simp [complexVector, fourier, vector, complexPairs, last, hx]
  · linear_combination (c : ℂ) * omega_sum
  · linear_combination (b : ℂ) * omega_sum

theorem complex_mem (P : P256.E.Point) (j : Fin 3) : complexVector P j ∈ H := by
  rw [complex_exact]
  exact H.add_mem (by simp) (H.mul_mem (by simp) omega_mem)

theorem omega_conj : (starRingEnd ℂ) ω = ω^2 := by
  apply mul_left_cancel₀ (omega_primitive.ne_zero (by decide))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, omega_primitive.norm'_eq_one (by decide),
    one_pow, Complex.ofReal_one, ← pow_succ', omega_primitive.pow_eq_one]

/-- The last two entries are conjugate for every point, even though the
collection of full triples spans the three-dimensional complex space. -/
theorem complex_conjugates (P : P256.E.Point) :
    (starRingEnd ℂ) (complexVector P 1) = complexVector P 2 := by
  rw [complex_exact, complex_exact, map_add, map_mul, map_ratCast, map_ratCast, omega_conj]
  unfold complexPairs
  generalize coordinates (raw P) = q
  obtain ⟨a, b, c⟩ := q
  simp [last]
  linear_combination ((b : ℂ) - c) * omega_sum

theorem negative_example : complexVector (-atZero) = ![1, -2 * ω, -2 * ω^2] := by
  funext j
  rw [complex_exact]
  fin_cases j <;> norm_num [complexPairs, checked_examples.2.1, last]
  linear_combination 2 * omega_sum

theorem nonreal_example : (complexVector (-atZero) 1).im ≠ 0 := by
  intro h
  have he := (Complex.conj_eq_iff_im.mpr h).symm.trans (complex_conjugates (-atZero))
  rw [negative_example] at he
  have heq : ω^1 = ω^2 := by
    rw [pow_one]
    exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) he
  exact (by decide : (1 : ℕ) ≠ 2)
    (omega_primitive.pow_inj (by decide) (by decide) heq)

#eval List.ofFn (complexPairs (some (0, yZero)))
#eval List.ofFn (complexPairs (some (0, pR - yZero)))
#eval List.ofFn (complexPairs (some (8, Examples.ordinate)))

#print axioms fourier_twice
#print axioms complex_injective
#print axioms complex_spans
#print axioms complex_exact
#print axioms complex_mem
#print axioms complex_conjugates
#print axioms nonreal_example

end CompactDualSpectrum.Three
