import PrimeProth
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
Write t = 2^b with b positive and even. The base t+1 has Jacobi symbol −1
modulo N = t²−t+1 because N reduces to 3 modulo t+1, and t+1 reduces to 2
modulo 3. Both applications of reciprocity have positive sign since t+1 ≡ 1
modulo 4. This does not require t+1 to be prime.
-/

namespace CompactDualSpectrum

/-- Evaluate the Jacobi symbol before any primality assumption. -/
theorem solinas_jacobi_witness {n b : ℕ} (hb : 2 ≤ b) (heven : Even b)
    (he : n = (2 ^ b - 1) * 2 ^ b + 1) :
    jacobiSym (↑(2 ^ b + 1 : ℕ)) n = -1 := by
  let t := 2 ^ b
  have ht : 4 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  change n = (t - 1) * t + 1 at he
  change jacobiSym (↑(t + 1 : ℕ)) n = -1
  have ht4 : t % 4 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hb)
  have ht3 : t % 3 = 1 := by
    unfold t
    obtain ⟨m, hm⟩ := heven
    rw [hm, ← two_mul, pow_mul]
    have h : (2 ^ 2) ^ m ≡ 1 ^ m [MOD 3] :=
      Nat.ModEq.pow m (by decide : 2 ^ 2 ≡ 1 [MOD 3])
    rw [one_pow] at h
    exact h
  have hodd : Odd n := by
    rw [Nat.odd_iff, he, Nat.add_mod, Nat.mul_mod, show t % 2 = 0 by omega]
    simp
  have hm : (n : ℤ) % ↑(t + 1 : ℕ) = ↑(3 : ℕ) % (↑(t + 1 : ℕ) : ℤ) := by
    have hid : (n : ℤ) = 3 + ((t : ℤ) - 2) * ↑(t + 1 : ℕ) := by
      rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t)]
      push_cast
      ring
    rw [hid]
    simp
  have h4 : (t + 1) % 4 = 1 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four h4 hodd,
    jacobiSym.mod_left' hm,
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) h4,
    jacobiSym.mod_left, ← Int.natCast_mod, show (t + 1) % 3 = 2 by omega]
  norm_num

/-- A single deterministic modular exponentiation tests every member of
the family with even exponent b ≥ 2. -/
theorem solinas_prime_iff_witness {n b : ℕ} (hb : 2 ≤ b) (heven : Even b)
    (he : n = (2 ^ b - 1) * 2 ^ b + 1) :
    n.Prime ↔ ((2 : ZMod n) ^ b + 1) ^ ((n - 1) / 2) = -1 := by
  have ht : 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  constructor
  · intro hp
    haveI : Fact n.Prime := ⟨hp⟩
    have hodd : Odd n := by
      rw [he]
      have hpow : Even (2 ^ b : ℕ) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      exact (hpow.mul_left _).add_one
    have hh : n / 2 = (n - 1) / 2 := by
      rw [Nat.odd_iff] at hodd
      omega
    have hw := legendreSym.eq_pow n (↑(2 ^ b + 1 : ℕ))
    rw [jacobiSym.legendreSym.to_jacobiSym, solinas_jacobi_witness hb heven he, hh] at hw
    push_cast at hw
    exact hw.symm
  · exact prime_of_proth_witness (by omega : 0 < b) (by omega : 0 < 2 ^ b - 1)
      (by omega) he _

end CompactDualSpectrum

#print axioms CompactDualSpectrum.solinas_jacobi_witness
#print axioms CompactDualSpectrum.solinas_prime_iff_witness
