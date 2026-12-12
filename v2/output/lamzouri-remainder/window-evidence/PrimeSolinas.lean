import PrimeSolinasWitness
import PrimeSingleMode
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.ReduceModChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
A fixed-base deterministic predicate for a sparse family of Solinas numbers.
If b ≥ 2 and 3 does not divide b, the number N = 2^(2b) − 2^b + 1 is
1 modulo 4 and either 3 or 6 modulo 7. Thus 7 is a nonresidue whenever N
is prime. Conversely the 2-part of N − 1 is large enough for Proth's test.
-/

namespace CompactDualSpectrum

def solinasCandidate (b : ℕ) : ℕ := (2 ^ b - 1) * 2 ^ b + 1

theorem solinasCandidate_eq (b : ℕ) :
    solinasCandidate b = 2 ^ (2 * b) - 2 ^ b + 1 := by
  rw [solinasCandidate, Nat.sub_mul, one_mul, two_mul, pow_add]

theorem solinasCandidate_mod_four {b : ℕ} (hb : 2 ≤ b) : solinasCandidate b % 4 = 1 := by
  have hd : 4 ∣ (2 ^ b - 1) * 2 ^ b :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 hb) _
  have hm := Nat.mod_eq_zero_of_dvd hd
  unfold solinasCandidate
  omega

theorem solinasCandidate_mod_seven {b : ℕ} (h3 : ¬ 3 ∣ b) :
    solinasCandidate b % 7 = 3 ∨ solinasCandidate b % 7 = 6 := by
  have he : 2 ^ b % 7 = (2 : ℕ) ^ (b % 3) % 7 := by
    calc
      _ = (2 ^ (b % 3 + 3 * (b / 3))) % 7 := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 3)]
        norm_num
  have h : 2 ^ b % 7 = 2 ∨ (2 : ℕ) ^ b % 7 = 4 := by
    rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with hb | hb <;>
      rw [he, hb] <;> decide
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [solinasCandidate, Nat.add_mod, Nat.mul_mod]
  rcases h with h | h
  · rw [h, show (2 ^ b - 1) % 7 = 1 by omega]
    decide
  · rw [h, show (2 ^ b - 1) % 7 = 3 by omega]
    decide

/-- Quadratic reciprocity supplies a deterministic choice of witness. -/
theorem seven_half_pow_of_prime {n : ℕ} (hp : n.Prime) (h4 : n % 4 = 1)
    (h7 : n % 7 = 3 ∨ n % 7 = 6) : (7 : ZMod n) ^ ((n - 1) / 2) = -1 := by
  haveI : Fact n.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h : legendreSym n 7 = -1 := by
    rw [show (7 : ℤ) = (7 : ℕ) by rfl, ← legendreSym.quadratic_reciprocity_one_mod_four h4
      (by decide : (7 : ℕ) ≠ 2), legendreSym.mod]
    rcases h7 with h7 | h7 <;> rw_mod_cast [h7] <;> norm_num <;> rfl
  have he := legendreSym.eq_pow n 7
  rw [h] at he
  rw [show (n - 1) / 2 = n / 2 by omega]
  simpa using he.symm

/-- The base is fixed before testing. No search for a nonresidue is needed. -/
theorem solinas_prime_iff_seven {b : ℕ} (hb : 2 ≤ b) (h3 : ¬ 3 ∣ b) :
    (solinasCandidate b).Prime ↔ (7 : ZMod (solinasCandidate b)) ^
      ((solinasCandidate b - 1) / 2) = -1 := by
  have h : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
  exact ⟨fun hp ↦ seven_half_pow_of_prime hp (solinasCandidate_mod_four hb)
    (solinasCandidate_mod_seven h3),
    prime_of_proth_witness (b := b) (k := 2 ^ b - 1) (by omega) (by omega) (by omega) rfl 7⟩

theorem solinas_factorial_mode_iff_seven {b : ℕ} (hb : 2 ≤ b) (h3 : ¬ 3 ∣ b)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (solinasCandidate b)) :
    (coprimalityPolynomial (solinasCandidate b)).eval₂ (Int.castRingHom ℂ)
      (ζ ^ (solinasCandidate b).sqrt.factorial) = -1 ↔
      (7 : ZMod (solinasCandidate b)) ^ ((solinasCandidate b - 1) / 2) = -1 := by
  have hpow : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
  have hn : 1 < solinasCandidate b :=
    Nat.succ_lt_succ (Nat.mul_pos (by omega : 0 < 2 ^ b - 1) (by omega : 0 < 2 ^ b))
  have ho : Odd (solinasCandidate b) := Nat.odd_iff.mpr (by
    have := solinasCandidate_mod_four hb
    omega)
  exact (prime_iff_single_factorial_mode hn ho le_rfl (Nat.sqrt_lt_self hn) hζ).symm.trans
    (solinas_prime_iff_seven hb h3)

/-- Odd exponents bigger than one always supply the factor 3. -/
theorem solinas_composite_of_odd {b : ℕ} (hb : 2 ≤ b) (ho : Odd b) :
    ¬ (solinasCandidate b).Prime := by
  have hpow : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have hgt : 3 < solinasCandidate b := by
    have h := Nat.le_mul_of_pos_left (2 ^ b) (show 0 < 2 ^ b - 1 by omega)
    unfold solinasCandidate
    omega
  have hm : (2 : ℕ) ^ b % 3 = 2 := by
    obtain ⟨j, rfl⟩ := ho
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 2)]
    norm_num
  have hd : 3 ∣ solinasCandidate b := by
    rw [Nat.dvd_iff_mod_eq_zero, solinasCandidate, Nat.add_mod, Nat.mul_mod,
      show (2 ^ b - 1) % 3 = 1 by omega, hm]
  exact fun hp ↦ hgt.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)

/-- The full sparse family for b ≥ 2. At b = 1 the input is the prime 3. -/
theorem solinas_prime_iff {b : ℕ} (hb : 2 ≤ b) :
    (solinasCandidate b).Prime ↔ Even b ∧
      ((2 : ZMod (solinasCandidate b)) ^ b + 1) ^ ((solinasCandidate b - 1) / 2) = -1 := by
  by_cases he : Even b
  · rw [and_iff_right he]
    exact solinas_prime_iff_witness hb he rfl
  · exact iff_of_false (solinas_composite_of_odd hb (Nat.not_even_iff_odd.mp he))
      (fun h ↦ he h.1)

theorem solinas_factorial_mode_iff {b : ℕ} (hb : 2 ≤ b)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (solinasCandidate b)) :
    (coprimalityPolynomial (solinasCandidate b)).eval₂ (Int.castRingHom ℂ)
      (ζ ^ (solinasCandidate b).sqrt.factorial) = -1 ↔ Even b ∧
      ((2 : ZMod (solinasCandidate b)) ^ b + 1) ^ ((solinasCandidate b - 1) / 2) = -1 := by
  have hpow : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
  have hn : 1 < solinasCandidate b :=
    Nat.succ_lt_succ (Nat.mul_pos (by omega : 0 < 2 ^ b - 1) (by omega : 0 < 2 ^ b))
  have ho : Odd (solinasCandidate b) := Nat.odd_iff.mpr (by
    have := solinasCandidate_mod_four hb
    omega)
  exact (prime_iff_single_factorial_mode hn ho le_rfl (Nat.sqrt_lt_self hn) hζ).symm.trans
    (solinas_prime_iff hb)

set_option maxRecDepth 4096 in
/-- A concrete 64-bit certificate using verified binary modular exponentiation. -/
theorem goldilocks_prime : Nat.Prime 18446744069414584321 := by
  change (solinasCandidate 32).Prime
  apply (solinas_prime_iff_seven (b := 32) (by decide) (by decide)).mpr
  have h : (7 : ZMod 18446744069414584321) ^ (4294967295 : ℕ) = 1753635133440165772 := by
    reduce_mod_char
  have hg : (1753635133440165772 : ZMod 18446744069414584321) ^ (2147483648 : ℕ) = -1 := by
    reduce_mod_char
  exact (pow_mul (7 : ZMod 18446744069414584321) 4294967295 2147483648).trans
    ((congrArg (fun x ↦ x ^ (2147483648 : ℕ)) h).trans hg)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.solinasCandidate_eq
#print axioms CompactDualSpectrum.solinasCandidate_mod_four
#print axioms CompactDualSpectrum.solinasCandidate_mod_seven
#print axioms CompactDualSpectrum.seven_half_pow_of_prime
#print axioms CompactDualSpectrum.solinas_prime_iff_seven
#print axioms CompactDualSpectrum.solinas_factorial_mode_iff_seven
#print axioms CompactDualSpectrum.solinas_composite_of_odd
#print axioms CompactDualSpectrum.solinas_prime_iff
#print axioms CompactDualSpectrum.solinas_factorial_mode_iff
#print axioms CompactDualSpectrum.goldilocks_prime
