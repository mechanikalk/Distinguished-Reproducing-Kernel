import GaussianEulerRecursion

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction zeta
namespace CompactDualSpectrum

private def linearEulerPrefix (g : ArithmeticFunction ℝ) (S : Finset ℕ) : ArithmeticFunction ℝ :=
  ∏ p ∈ S, (1 - gaussianNormAtom p (g p))

private theorem linearEulerPrefix_sieve (g : ArithmeticFunction ℝ)
    (hmul : ∀ p n, p ≠ 0 → n ≠ 0 → g (p*n) = g p * g n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {n : ℕ} (hn : n ≠ 0) :
    (linearEulerPrefix g S * g) n = if ∀ p ∈ S, ¬ p ∣ n then g n else 0 := by
  induction S using Finset.induction_on generalizing n with
  | empty => simp [linearEulerPrefix]
  | @insert p S hp ih =>
    have hprime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hrec : linearEulerPrefix g (insert p S) =
        (1 - gaussianNormAtom p (g p)) * linearEulerPrefix g S := by
      simp [linearEulerPrefix, hp]
    rw [hrec, mul_assoc, sub_mul, one_mul,
      show ∀ f h : ArithmeticFunction ℝ, (f-h) n = f n - h n from fun _ _ ↦ rfl,
      gaussianNormAtom_mul_apply hprime.ne_zero, ih hS' hn]
    by_cases hdiv : p ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      have hm := right_ne_zero_of_mul hn
      have hdiv : p ∣ p*m := dvd_mul_right _ _
      have hbad : ¬ ∀ q ∈ insert p S, ¬ q ∣ p*m :=
        fun h ↦ h p (mem_insert_self _ _) hdiv
      have he : (∀ q ∈ S, ¬ q ∣ p*m) ↔ ∀ q ∈ S, ¬ q ∣ m := by
        constructor
        · exact fun h q hq hqm ↦ h q hq (dvd_mul_of_dvd_right hqm _)
        · intro h q hq hd
          rcases (hS' q hq).dvd_mul.mp hd with hqp | hqm
          · exact hp (((Nat.prime_dvd_prime_iff_eq (hS' q hq) hprime).mp hqp) ▸ hq)
          · exact h q hq hqm
      rw [if_pos hdiv, Nat.mul_div_cancel_left _ hprime.pos, ih hS' hm, if_neg hbad]
      by_cases h : ∀ q ∈ S, ¬ q ∣ m
      · rw [if_pos (he.mpr h), if_pos h, hmul p m hprime.ne_zero hm, sub_self]
      · rw [if_neg (fun ha ↦ h (he.mp ha)), if_neg h, mul_zero, sub_zero]
    · rw [if_neg hdiv, sub_zero]
      simp [hdiv]

private theorem linearEulerPrefix_smooth (g : ArithmeticFunction ℝ) (h1 : g 1 = 1)
    (hmul : ∀ p n, p ≠ 0 → n ≠ 0 → g (p*n) = g p * g n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ)
    (hsmooth : ∀ p, Nat.Prime p → p ∣ n → p ∈ S) :
    (linearEulerPrefix g S * g) n = (1 : ArithmeticFunction ℝ) n := by
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  rw [linearEulerPrefix_sieve g hmul S hS h0]
  rcases eq_or_ne n 1 with rfl | hn
  · have h : ∀ p ∈ S, ¬ p ∣ 1 := fun p hp ↦ (hS p hp).not_dvd_one
    rw [if_pos h, h1, one_one]
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    have h : ¬ ∀ q ∈ S, ¬ q ∣ n := fun hall ↦ hall p (hsmooth p hp hpd) hpd
    rw [if_neg h, one_apply_ne hn]

private theorem convolution_congr_on_divisors (n : ℕ) {f g u v : ArithmeticFunction ℝ}
    (h₁ : ∀ d, d ∣ n → f d = g d) (h₂ : ∀ d, d ∣ n → u d = v d) :
    (f*u) n = (g*v) n := by
  rw [mul_apply, mul_apply]
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨h, _⟩ := Nat.mem_divisorsAntidiagonal.mp ht
  rw [h₁ t.1 ⟨t.2,h.symm⟩, h₂ t.2 ⟨t.1, h.symm.trans (Nat.mul_comm _ _)⟩]

/-- The finite inverse Euler product has the exact Gaussian Möbius coefficient
at every index whose prime divisors are all present. -/
theorem gaussianEulerPrefix_eq_inverseCoeff (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (n : ℕ) (hsmooth : ∀ p, Nat.Prime p → p ∣ n → p ∈ S) :
    gaussianEulerPrefix S n = gaussianInverseCoeff n := by
  let Z : ArithmeticFunction ℝ := ζ
  let X := gaussianCharCoeff
  have hZ {k : ℕ} (hk : k ≠ 0) : Z k = 1 := by simp [Z, natCoe_apply, zeta_apply_ne hk]
  have hmZ (p m : ℕ) (hp : p ≠ 0) (hm : m ≠ 0) : Z (p*m) = Z p * Z m := by
    rw [hZ (mul_ne_zero hp hm), hZ hp, hZ hm, one_mul]
  have hmX (p m : ℕ) (_ : p ≠ 0) (_ : m ≠ 0) : X (p*m) = X p * X m := by
    change ((ZMod.χ₄ ((p*m : ℕ) : ZMod 4) : ℤ) : ℝ) = _
    rw [Nat.cast_mul, map_mul, Int.cast_mul]
    rfl
  have hX1 : X 1 = 1 := by norm_num [X, gaussianCharCoeff, ZMod.χ₄_nat_eq_if_mod_four]
  have hf : gaussianEulerPrefix S = linearEulerPrefix Z S * linearEulerPrefix X S := by
    rw [gaussianEulerPrefix, linearEulerPrefix, linearEulerPrefix, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp ↦ by rw [gaussianEulerFactor, hZ (hS p hp).ne_zero]
  have hunit (d : ℕ) (hd : d ∣ n) :
      (gaussianEulerPrefix S * gaussianIdealCoeff) d = (1 : ArithmeticFunction ℝ) d := by
    have heq : gaussianEulerPrefix S * gaussianIdealCoeff =
        (linearEulerPrefix Z S * Z) * (linearEulerPrefix X S * X) := by
      rw [hf, gaussianIdealCoeff]
      change (_ * _) * (Z * X) = _
      ring
    rw [heq, ← one_mul (1 : ArithmeticFunction ℝ)]
    apply convolution_congr_on_divisors
    · exact fun k hk ↦ linearEulerPrefix_smooth Z (hZ one_ne_zero) hmZ S hS k
        (fun p hp hpk ↦ hsmooth p hp (hpk.trans (hk.trans hd)))
    · exact fun k hk ↦ linearEulerPrefix_smooth X hX1 hmX S hS k
        (fun p hp hpk ↦ hsmooth p hp (hpk.trans (hk.trans hd)))
  calc
    gaussianEulerPrefix S n = ((gaussianEulerPrefix S * gaussianIdealCoeff) * gaussianInverseCoeff) n := by
      rw [mul_assoc, mul_comm gaussianIdealCoeff, gaussianInverseCoeff_mul_idealCoeff, mul_one]
    _ = ((1 : ArithmeticFunction ℝ) * gaussianInverseCoeff) n :=
      convolution_congr_on_divisors n hunit (fun _ _ ↦ rfl)
    _ = gaussianInverseCoeff n := by rw [one_mul]

/-- Taking every prime through a cutoff identifies all coefficients through
the cutoff at once, including index zero. -/
theorem gaussianEulerPrefix_eq_inverseCoeff_of_le (N n : ℕ) (hn : n ≤ N) :
    gaussianEulerPrefix ((range (N+1)).filter Nat.Prime) n = gaussianInverseCoeff n := by
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  apply gaussianEulerPrefix_eq_inverseCoeff _ (fun p hp ↦ (mem_filter.mp hp).2)
  intro p hp hpd
  exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpd; omega), hp⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.gaussianEulerPrefix_eq_inverseCoeff
#print axioms CompactDualSpectrum.gaussianEulerPrefix_eq_inverseCoeff_of_le
