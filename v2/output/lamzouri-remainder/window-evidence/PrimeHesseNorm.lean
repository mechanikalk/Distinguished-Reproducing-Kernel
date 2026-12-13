import PrimeEndomorphismP256

/-!
# Endomorphisms whose degree is a power of three

In the P-256 Frobenius order, a norm divisible by nine forces both
coefficients to be divisible by three. Dividing out this integer factor
reduces the degree exponent by two. Interpreting this arithmetic as a
statement about isogenies uses the identification of the geometric
endomorphism ring with ℤ[π] and the degree with the norm.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

private theorem residues :
    ∀ a b : ZMod 9, a^2 + 7*a*b + 4*b^2 = 0 → 3*a = 0 ∧ 3*b = 0 := by
  decide +kernel

theorem nine_dvd_norm (u v : ℤ) :
    9 ∣ frobeniusNorm u v ↔ 3 ∣ u ∧ 3 ∣ v := by
  constructor
  · intro h
    have hn : ((frobeniusNorm u v : ℤ) : ZMod 9) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr h
    have ht : (t : ZMod 9) = 7 := by decide +kernel
    have hp : (pR : ZMod 9) = 4 := by decide +kernel
    unfold frobeniusNorm at hn
    push_cast at hn
    rw [ht, hp] at hn
    have div (a : ℤ) (ha : 3*(a : ZMod 9) = 0) : 3 ∣ a := by
      have h9 : (9 : ℤ) ∣ 3*a := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
        push_cast
        exact ha
      omega
    obtain ⟨hu,hv⟩ := residues _ _ hn
    exact ⟨div u hu, div v hv⟩
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    refine ⟨frobeniusNorm x y, ?_⟩
    unfold frobeniusNorm
    ring

theorem norm_three_pow (u v : ℤ) (d : ℕ) (h : frobeniusNorm u v = 3^d) :
    v = 0 ∧ ∃ k : ℕ, d = 2*k ∧ (u = 3^k ∨ u = -(3^k)) := by
  induction d using Nat.twoStepInduction generalizing u v with
  | zero =>
    rw [pow_zero] at h
    obtain ⟨hv,hu⟩ := (norm_one_iff u v).mp h
    exact ⟨hv,0,rfl,by simpa only [pow_zero] using hu⟩
  | one =>
    rw [pow_one] at h
    exact False.elim (no_norm_three u v h)
  | more d ih _ =>
    have he : frobeniusNorm u v = 9 * 3^d := by
      rw [h, pow_add, mul_comm]
      norm_num
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := (nine_dvd_norm u v).mp ⟨3^d,he⟩
    have hr : frobeniusNorm x y = 3^d := by
      apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
      rw [← he]
      unfold frobeniusNorm
      ring
    obtain ⟨hy,k,hk,hx⟩ := ih x y hr
    refine ⟨by rw [hy,mul_zero], k+1, by omega, ?_⟩
    rw [pow_succ]
    rcases hx with hx | hx
    · left
      rw [hx,mul_comm]
    · right
      rw [hx,mul_neg,mul_comm]

theorem norm_three_pow_iff (u v : ℤ) (d : ℕ) :
    frobeniusNorm u v = 3^d ↔
      v = 0 ∧ ∃ k : ℕ, d = 2*k ∧ (u = 3^k ∨ u = -(3^k)) := by
  refine ⟨norm_three_pow u v d, ?_⟩
  rintro ⟨rfl,k,rfl,hk⟩
  rw [mul_comm 2 k,pow_mul]
  rcases hk with rfl | rfl <;> simp [frobeniusNorm]

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.nine_dvd_norm
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.norm_three_pow
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.norm_three_pow_iff
