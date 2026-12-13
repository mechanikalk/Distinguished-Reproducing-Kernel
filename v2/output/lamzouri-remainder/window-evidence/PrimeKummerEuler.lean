import PrimePairedStage
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# A fixed Euler test for Kummer extensions

In the class 5 modulo 12, every prime passes the Euler test at 3. For
any candidate passing this test, the same base yields primitive roots of
the specified power-of-two order in every residue characteristic.
-/

namespace CompactDualSpectrum

/-- Binary powering with a single recursive call per exponent bit. -/
def kummerPow (n a e : ℕ) : ℕ :=
  if e = 0 then 1 % n else
    let b := kummerPow n a (e / 2)
    (b * b * a ^ (e % 2)) % n
termination_by e
decreasing_by omega

theorem kummerPow_lt {n : ℕ} (hn : 0 < n) (a e : ℕ) : kummerPow n a e < n := by
  rw [kummerPow]
  split <;> exact Nat.mod_lt _ hn

theorem kummerPow_spec (n a e : ℕ) : (kummerPow n a e : ZMod n) = (a : ZMod n) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [kummerPow]
    split
    · subst e
      rw [ZMod.natCast_mod, Nat.cast_one, pow_zero]
    · dsimp only
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
        ih (e / 2) (by omega), ← sq, ← pow_mul, ← pow_add,
        Nat.mul_comm _ 2, Nat.div_add_mod]

/-- Transport the computed residue to any field whose characteristic divides n. -/
theorem kummerPow_red {n p : ℕ} {K : Type*} [Field K] [CharP K p]
    (hpn : p ∣ n) (a e : ℕ) : (kummerPow n a e : K) = (a : K) ^ e := by
  simpa only [map_natCast, map_pow] using
    congrArg (ZMod.castHom hpn K) (kummerPow_spec n a e)

/-- Reciprocity reduces the choice of a nonresidue to the class 2 modulo 3. -/
theorem kummer_three_prime {n : ℕ} (hp : n.Prime) (hmod : n % 12 = 5) :
    kummerPow n 3 ((n - 1) / 2) = n - 1 := by
  haveI : Fact n.Prime := ⟨hp⟩
  have h4 : n % 4 = 1 := by omega
  have h3 : n % 3 = 2 := by omega
  have h : legendreSym n 3 = -1 := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, ← legendreSym.quadratic_reciprocity_one_mod_four h4
      (by decide : (3 : ℕ) ≠ 2), legendreSym.mod]
    rw_mod_cast [h3]
    norm_num
    rfl
  have he := legendreSym.eq_pow n 3
  rw [h] at he
  have hw : (kummerPow n 3 ((n - 1) / 2) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [kummerPow_spec, Nat.cast_sub hp.one_le, CharP.cast_eq_zero (ZMod n) n,
      show (n - 1) / 2 = n / 2 by omega]
    simpa using he.symm
  simpa only [ZMod.val_natCast_of_lt (kummerPow_lt hp.pos _ _),
    ZMod.val_natCast_of_lt (show n - 1 < n by omega)] using congrArg ZMod.val hw

/-- The negative half-power forces exact order at every prime factor, even
when the candidate is composite. -/
theorem kummer_root_of_half_pow {n d s p : ℕ} (hn : 1 < n) (hmod : n % 12 = 5)
    (hs : 0 < s) (hd : d = 2 ^ s) (hdv : d ∣ n - 1)
    (hhalf : kummerPow n 3 ((n - 1) / 2) = n - 1) (hp : p.Prime) (hpn : p ∣ n)
    {K : Type*} [Field K] [CharP K p] :
    IsPrimitiveRoot ((kummerPow n 3 ((n - 1) / d) : ℕ) : K) d := by
  have hp2 : p ≠ 2 := (Nat.odd_iff.mpr (show n % 2 = 1 by omega)).ne_two_of_dvd_nat hpn
  haveI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have he : (n - 1) / d * 2 ^ t = (n - 1) / 2 := by
    rw [← Nat.mul_div_cancel ((n - 1) / d * 2 ^ t) Nat.two_pos, mul_assoc,
      ← pow_succ, ← hd, Nat.div_mul_cancel hdv]
  have hw : (kummerPow n 3 ((n - 1) / d) : K) ^ (2 ^ t) = -1 := by
    rw [kummerPow_red hpn, ← pow_mul, he, ← kummerPow_red hpn, hhalf,
      Nat.cast_sub hn.le, (CharP.cast_eq_zero_iff K p n).mpr hpn, Nat.cast_one, zero_sub]
  rw [IsPrimitiveRoot.iff_orderOf]
  refine Eq.trans ?_ hd.symm
  apply orderOf_eq_prime_pow
  · rw [hw]
    exact CharP.neg_one_ne_one K p
  · rw [pow_succ, pow_mul, hw, neg_one_sq]

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummerPow_lt
#print axioms CompactDualSpectrum.kummerPow_spec
#print axioms CompactDualSpectrum.kummerPow_red
#print axioms CompactDualSpectrum.kummer_three_prime
#print axioms CompactDualSpectrum.kummer_root_of_half_pow
