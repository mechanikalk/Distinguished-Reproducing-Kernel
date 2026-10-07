import SelbergZeta.EulerProduct
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Estimates and nonvanishing for the genuine unitary determinant factors. -/

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator

namespace SelbergZeta

theorem norm_prod_perturbation {ι : Type*} (t : Finset ι) (f g : ι → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ i ∈ t, ‖f i‖ ≤ 2)
    (hg : ∀ i ∈ t, ‖g i‖ ≤ 1) (hd : ∀ i ∈ t, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ t, f i) - ∏ i ∈ t, g i‖ ≤ (3 : ℝ) ^ t.card * δ := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hδ
  | @insert a t hat ih =>
    have hi := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
    have hgprod : ‖∏ i ∈ t, g i‖ ≤ 1 := by
      rw [norm_prod]
      calc
        (∏ i ∈ t, ‖g i‖) ≤ ∏ _i ∈ t, (1 : ℝ) :=
          Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
            (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        _ = 1 := by simp
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have heq : f a * (∏ i ∈ t, f i) - g a * (∏ i ∈ t, g i) =
        f a * ((∏ i ∈ t, f i) - ∏ i ∈ t, g i) +
          (f a - g a) * (∏ i ∈ t, g i) := by ring
    rw [heq]
    calc
      _ ≤ ‖f a‖ * ‖(∏ i ∈ t, f i) - ∏ i ∈ t, g i‖ +
          ‖f a - g a‖ * ‖∏ i ∈ t, g i‖ := by
        simpa only [norm_mul] using norm_add_le
          (f a * ((∏ i ∈ t, f i) - ∏ i ∈ t, g i))
          ((f a - g a) * (∏ i ∈ t, g i))
      _ ≤ 2 * ((3 : ℝ) ^ t.card * δ) + δ * 1 := by
        exact add_le_add
          (mul_le_mul (hf a (Finset.mem_insert_self _ _)) hi (norm_nonneg _) (by norm_num))
          (mul_le_mul (hd a (Finset.mem_insert_self _ _)) hgprod (norm_nonneg _) hδ)
      _ ≤ 3 ^ (t.card + 1) * δ := by
        have hp : (1 : ℝ) ≤ 3 ^ t.card := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        nlinarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A dimension-dependent uniform bound, without choosing eigenvalues. -/
theorem norm_det_one_sub_unitary_le (U : Matrix.unitaryGroup n ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖(1 - z • (U : Matrix n n ℂ)).det - 1‖ ≤
      ((Fintype.card (Equiv.Perm n) : ℝ) * 3 ^ Fintype.card n) * ‖z‖ := by
  have hentry (i j : n) : ‖(1 : Matrix n n ℂ) i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hdiff (i j : n) :
      ‖(1 - z • (U : Matrix n n ℂ)) i j - (1 : Matrix n n ℂ) i j‖ ≤ ‖z‖ := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_sub_cancel_left, norm_neg,
      norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary U.property i j)
  have hbound (i j : n) : ‖(1 - z • (U : Matrix n n ℂ)) i j‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : Matrix n n ℂ) i j‖ + ‖z * (U : Matrix n n ℂ) i j‖ := norm_sub_le _ _
      _ ≤ 1 + ‖z‖ := add_le_add (hentry i j)
        (by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (entry_norm_bound_of_unitary U.property i j))
      _ ≤ 2 := by linarith
  rw [← Matrix.det_one (n := n) (R := ℂ), Matrix.det_apply, Matrix.det_apply,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ σ : Equiv.Perm n,
        ‖σ.sign • (∏ i, (1 - z • (U : Matrix n n ℂ)) (σ i) i) -
          σ.sign • (∏ i, (1 : Matrix n n ℂ) (σ i) i)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, (3 : ℝ) ^ Fintype.card n * ‖z‖ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [← smul_sub, norm_units_zsmul]
      exact norm_prod_perturbation Finset.univ _ _ (norm_nonneg _)
        (fun i _ ↦ hbound (σ i) i) (fun i _ ↦ hentry (σ i) i)
        (fun i _ ↦ hdiff (σ i) i)
    _ = _ := by simp [mul_assoc]

theorem det_one_sub_unitary_ne_zero (U : Matrix.unitaryGroup n ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) : (1 - z • (U : Matrix n n ℂ)).det ≠ 0 := by
  cases isEmpty_or_nonempty n with
  | inl h => simp
  | inr h =>
    have hu : ‖z • (U : Matrix n n ℂ)‖ < 1 := by
      rw [norm_smul, CStarRing.norm_coe_unitary, mul_one]
      exact hz
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hu)).ne_zero

/-- Determinant factors are unchanged by change of basis or conjugate representatives. -/
theorem det_one_sub_units_conj (V : (Matrix n n ℂ)ˣ) (A : Matrix n n ℂ) (z : ℂ) :
    (1 - z • ((V : Matrix n n ℂ) * A * (↑(V⁻¹) : Matrix n n ℂ))).det =
      (1 - z • A).det := by
  have h : 1 - z • ((V : Matrix n n ℂ) * A * (↑(V⁻¹) : Matrix n n ℂ)) =
      (V : Matrix n n ℂ) * (1 - z • A) * (↑(V⁻¹) : Matrix n n ℂ) := by
    simp [mul_sub, sub_mul]
  rw [h, Matrix.det_units_conj]

end SelbergZeta
