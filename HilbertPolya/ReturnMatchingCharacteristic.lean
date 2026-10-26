import HilbertPolya.ReturnMatchingReadout
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Finite characteristic calculations for the actual quarter-return pair blocks
and their graded cancellation. A trace is the first logarithmic coefficient
of the determinant. No infinite determinant, continuation, or arithmetic
zero-spectrum identity is assumed by these finite statements.
-/
noncomputable section
namespace HilbertPolya.ReturnMatchingCharacteristic

open Matrix

/-- Actual quarter-return block on the ordered pair (m,n),(n,m). -/
def quarterBlock (m n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (-1)^n; (-1)^m, 0]

theorem quarter_block_characteristic (m n : ℕ) (x : ℂ) :
    (1 - x • quarterBlock m n).det = 1 - (-1 : ℂ)^(m+n) * x^2 := by
  simp [quarterBlock, Matrix.det_fin_two, pow_add]
  ring

/-- A paired Hermitian-return block has reciprocal off-diagonal phases. -/
def signedBlock (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0,b;a,0]

theorem signed_block_characteristic (a b x : ℂ) (hab : a*b = 1) :
    (1 - x • signedBlock a b).det = (1-x)*(1+x) := by
  simp only [signedBlock, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  linear_combination -x^2 * hab

/-- All four unsquared phases are retained in the finite cycle identity. -/
theorem four_cycle_characteristic (x : ℂ) :
    (1-x)*(1-Complex.I*x)*(1+x)*(1+Complex.I*x) = 1-x^4 := by
  calc
    _ = 1 - x^2 - Complex.I^2*x^2 + Complex.I^2*x^4 := by ring
    _ = 1-x^4 := by rw [Complex.I_sq]; ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite determinant of I-wB in diagonal energy coordinates. -/
def characteristic (b : ι → ℂ) (w : ℂ) : ℂ := ∏ i, (1-w*b i)

theorem characteristic_zero_parameter (b : ι → ℂ) : characteristic b 0 = 1 := by
  simp [characteristic]

theorem characteristic_zeros (b : ι → ℂ) (w : ℂ) :
    characteristic b w = 0 ↔ ∃ i, w*b i = 1 := by
  classical
  rw [characteristic, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.symm⟩

theorem characteristic_derivative_zero (b : ι → ℂ) :
    HasDerivAt (characteristic b) (-(∑ i, b i)) 0 := by
  classical
  have hf (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
      HasDerivAt (fun w : ℂ => 1-w*b i) (-b i) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      ((hasDerivAt_id (0 : ℂ)).mul_const (b i))
  simpa [characteristic, Finset.sum_neg_distrib] using HasDerivAt.fun_finset_prod hf

/-- Exact finite trace/characteristic relation, with no logarithm branch. -/
theorem trace_as_logarithmic_coefficient (b : ι → ℂ) :
    -(deriv (characteristic b) 0) / characteristic b 0 = ∑ i, b i := by
  rw [(characteristic_derivative_zero b).deriv, characteristic_zero_parameter]
  simp

/-- Shared plus/minus matching factors cancel only in the relative determinant. -/
theorem relative_characteristic_cancel (b : ι → ℂ) (c : κ → ℂ) (w : ℂ)
    (hc : characteristic c w ≠ 0) :
    characteristic (Sum.elim b c) w / characteristic c w = characteristic b w := by
  have h : characteristic (Sum.elim b c) w = characteristic b w * characteristic c w := by
    simp [characteristic, Fintype.prod_sum_type]
  rw [h, mul_div_cancel_right₀ _ hc]

/-- Specialization to the unpaired diagonal heat energies 1,2,... . -/
theorem diagonal_heat_trace_coefficient (d : ℕ) (q : ℂ) :
    -(deriv (characteristic (fun n : Fin d => q^(n.val+1))) 0) /
      characteristic (fun n : Fin d => q^(n.val+1)) 0 =
      ∑ n : Fin d, q^(n.val+1) :=
  trace_as_logarithmic_coefficient _

end HilbertPolya.ReturnMatchingCharacteristic
