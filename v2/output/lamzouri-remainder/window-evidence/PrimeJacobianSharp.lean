import PrimeJacobianCM

/-!
# A sharp lower bound for the quadratic expression from CM compression

Use coefficients a = u + vπ and b = w + sπ. The determinant condition
excludes proportional coefficient vectors. At least two of a, b and a−b
then have a nonzero π coefficient, while none can vanish. The arithmetic
here is independent of the geometric derivation of the expression.
-/

namespace CompactDualSpectrum.GridComparison.P256

def normFloor : ℤ := (absDisc + 1) / 4

def projectionSize (u v w s : ℤ) : ℤ :=
  frobeniusNorm u v + frobeniusNorm w s + frobeniusNorm (u-w) (v-s)

def projectionDet (u v w s : ℤ) : ℤ := v*w - u*s

private theorem floor_pos : 1 ≤ normFloor := by decide +kernel

private theorem sq_lower {x : ℤ} (h : x ≠ 0) : 1 ≤ x^2 := by
  rcases (show x ≤ -1 ∨ 1 ≤ x by omega) with h' | h' <;> nlinarith

private theorem norm_lower {u v : ℤ} (h : v ≠ 0) :
    normFloor ≤ frobeniusNorm u v := norm_minimum.1 _ _ h

private theorem integer_lower {u : ℤ} (h : u ≠ 0) : 1 ≤ frobeniusNorm u 0 := by
  simpa [frobeniusNorm] using sq_lower h

/-- Each possible position of the integral coefficient contributes at
least one. If all three are nonintegral they each contribute the floor. -/
theorem projectionSize_lower (u v w s : ℤ) (hk : projectionDet u v w s ≠ 0) :
    2*normFloor + 1 ≤ projectionSize u v w s := by
  unfold projectionSize
  unfold projectionDet at hk
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := by rintro rfl; simp at hk
    have hs : s ≠ 0 := by rintro rfl; simp at hk
    have h₁ := integer_lower hu
    have h₂ := norm_lower (u := w) hs
    have h₃ := norm_lower (u := u-w) (by omega : 0-s ≠ 0)
    omega
  have h₁ := norm_lower (u := u) hv
  by_cases hs : s = 0
  · subst s
    have hw : w ≠ 0 := by rintro rfl; simp at hk
    have h₂ := integer_lower hw
    have h₃ := norm_lower (u := u-w) (by omega : v-0 ≠ 0)
    omega
  have h₂ := norm_lower (u := w) hs
  by_cases he : v = s
  · subst s
    have hw : u-w ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h, mul_comm v, sub_self] at hk
      exact hk rfl
    have h₃ := integer_lower hw
    rw [sub_self]
    omega
  have h₃ := norm_lower (u := u-w) (sub_ne_zero.mpr he)
  have h₄ := floor_pos
  omega

theorem compression_lower (u v w s : ℤ) (hk : projectionDet u v w s ≠ 0) :
    4*(normFloor^2 + 10*normFloor - 2) ≤
      projectionSize u v w s ^ 2 + 9*absDisc*projectionDet u v w s ^ 2 := by
  calc
    _ = (2*normFloor + 1)^2 + 9*absDisc*1 := by decide +kernel
    _ ≤ _ := add_le_add
      (pow_le_pow_left₀ (by have := floor_pos; omega) (projectionSize_lower u v w s hk) 2)
      (mul_le_mul_of_nonneg_left (sq_lower hk) (by decide +kernel : 0 ≤ 9*absDisc))

/-- A single pair of coefficients attains both inequalities. -/
theorem compression_attained :
    let w := -(t-1) / 2
    projectionDet 1 0 w 1 = -1 ∧
    projectionSize 1 0 w 1 = 2*normFloor + 1 ∧
    projectionSize 1 0 w 1 ^ 2 + 9*absDisc*projectionDet 1 0 w 1 ^ 2 =
      4*(normFloor^2 + 10*normFloor - 2) := by
  decide +kernel

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.projectionSize_lower
#print axioms CompactDualSpectrum.GridComparison.P256.compression_lower
#print axioms CompactDualSpectrum.GridComparison.P256.compression_attained
