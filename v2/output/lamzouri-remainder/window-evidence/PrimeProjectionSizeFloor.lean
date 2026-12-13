import PrimeJacobianClassification

/-!
# Degree obstruction for geometric lifts of finite eigenrows

A row with coefficients u+vπ and w+sπ restricts to coefficients u+v and w+s
on rational points. The reduced row has Eisenstein norm divisible by n.
This gives a lower bound for the geometric degree, including rows whose
coefficient determinant vanishes. No assertion about evaluation cost is used.
-/

namespace CompactDualSpectrum.GridComparison.P256

open JacobianPairing

private theorem weight_pos {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < weight a b := by
  unfold weight
  rcases h with ha | hb
  · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (a-b), sq_nonneg b]
  · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (a-b), sq_nonneg a]

/-- For integer coefficients the degree is twice the positive norm. -/
theorem projectionSize_integer_floor (u w : ℤ) (hz : u ≠ 0 ∨ w ≠ 0)
    (hd : (nR : ℤ) ∣ weight u w) :
    2 * (nR : ℤ) ≤ projectionSize u 0 w 0 := by
  have he : projectionSize u 0 w 0 = 2 * weight u w := by
    unfold projectionSize frobeniusNorm weight
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (Int.le_of_dvd (weight_pos hz) hd) (by decide)

/-- Bounding the cross term of the positive definite quadratic form. -/
private theorem projection_cross_bound (a b v s : ℤ) :
    (2*(t-2)*((2*a-b)*v+(2*b-a)*s))^2 ≤
      (weight a b + (nR : ℤ)*weight v s)^2 := by
  let c := (2*a-b)*v+(2*b-a)*s
  have hc : c^2 ≤ 4 * weight a b * weight v s := by
    unfold c weight
    linear_combination 3 * sq_nonneg (a*s-b*v)
  have ht : 4*(t-2)^2 ≤ (nR : ℤ) := by decide +kernel
  calc
    _ = 4*(t-2)^2*c^2 := by unfold c; ring
    _ ≤ (nR : ℤ)*c^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg c)
    _ ≤ (nR : ℤ)*(4 * weight a b * weight v s) :=
      mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg _)
    _ ≤ _ := by linear_combination sq_nonneg (weight a b - (nR : ℤ)*weight v s)

/-- Every nonzero Frobenius contribution forces a larger degree. -/
theorem projectionSize_frobenius_floor (u v w s : ℤ)
    (hz : u+v ≠ 0 ∨ w+s ≠ 0) (hd : (nR : ℤ) ∣ weight (u+v) (w+s))
    (hf : v ≠ 0 ∨ s ≠ 0) :
    3 * (nR : ℤ) ≤ projectionSize u v w s := by
  have h₁ := Int.le_of_dvd (weight_pos hz) hd
  have h₂ : (nR : ℤ) ≤ (nR : ℤ)*weight v s :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (weight_pos hf)
  have he : projectionSize u v w s =
      2*(weight (u+v) (w+s) + (nR : ℤ)*weight v s) +
        (t-2)*((2*(u+v)-(w+s))*v+(2*(w+s)-(u+v))*s) := by
    unfold projectionSize frobeniusNorm weight t
    ring
  have h₃ := (abs_le_of_sq_le_sq' (projection_cross_bound (u+v) (w+s) v s)
    (by omega)).1
  linarith only [he, h₁, h₂, h₃]

/-- Uniform bound for all nonzero finite eigenrows, with or without
Frobenius terms. The lower bound also implies the earlier 2M bound. -/
theorem projectionSize_eigen_floor (u v w s : ℤ)
    (hz : u+v ≠ 0 ∨ w+s ≠ 0) (hd : (nR : ℤ) ∣ weight (u+v) (w+s)) :
    2 * (nR : ℤ) ≤ projectionSize u v w s := by
  by_cases hf : v ≠ 0 ∨ s ≠ 0
  · exact le_trans (by omega) (projectionSize_frobenius_floor u v w s hz hd hf)
  push Not at hf
  obtain ⟨rfl,rfl⟩ := hf
  simp only [add_zero] at hz hd
  exact projectionSize_integer_floor u w hz hd

/-- Stated directly using the finite eigenrow hypothesis in the scalar field. -/
theorem projectionSize_finite_row_floor (hn : nR.Prime) (u v w s : ℤ) (r : ZMod nR)
    (hz : ((u+v : ℤ) : ZMod nR) ≠ 0 ∨ ((w+s : ℤ) : ZMod nR) ≠ 0)
    (he : ((w+s : ℤ) : ZMod nR) = -r*((u+v : ℤ) : ZMod nR))
    (hr : r^2+r+1 = 0) :
    2 * (nR : ℤ) ≤ projectionSize u v w s ∧
      2 * normFloor ≤ projectionSize u v w s := by
  letI : Fact nR.Prime := ⟨hn⟩
  have hz' : u+v ≠ 0 ∨ w+s ≠ 0 := by
    rcases hz with h | h
    · exact Or.inl (fun h₀ => h (by rw [h₀, Int.cast_zero]))
    · exact Or.inr (fun h₀ => h (by rw [h₀, Int.cast_zero]))
  have hd : (nR : ℤ) ∣ weight (u+v) (w+s) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, weight, Int.cast_add, Int.cast_sub,
      Int.cast_pow, Int.cast_pow, Int.cast_mul, he]
    linear_combination ((u+v : ℤ) : ZMod nR)^2 * hr
  have h := projectionSize_eigen_floor u v w s hz' hd
  exact ⟨h, le_trans (by decide +kernel : 2 * normFloor ≤ 2 * (nR : ℤ)) h⟩

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.projectionSize_integer_floor
#print axioms CompactDualSpectrum.GridComparison.P256.projectionSize_frobenius_floor
#print axioms CompactDualSpectrum.GridComparison.P256.projectionSize_eigen_floor
#print axioms CompactDualSpectrum.GridComparison.P256.projectionSize_finite_row_floor
