import PrimeCubicHarmonic

/-!
# Extra factors from the derivative at the second harmonic

Testing the critical points of the transformed trace adds the condition
v² = 3. This condition can split a modulus even if v² = 1 never does so
on the original orbit.
-/

namespace CompactDualSpectrum

theorem secondTrace_critical {R : Type*} [CommRing R] (v : R) :
    secondTrace v ^ 2 - 1 = (v ^ 2 - 1) * (v ^ 2 - 3) := by
  unfold secondTrace
  ring

/-- Both factors can be read from the original trace without replaying the orbit. -/
theorem cubicFactor_second_eq (n x k : ℕ) [NeZero n] :
    cubicFactor n (secondSeed n x) k =
      Nat.gcd n (((cubicMode n x k) ^ 2 - 1).val * ((cubicMode n x k) ^ 2 - 3).val) := by
  rw [cubicFactor, cubicMode_second, secondTrace_critical, ZMod.val_mul,
    Nat.gcd_comm, ← Nat.gcd_rec]

/-- The transformed derivative gcd contains both component gcds. -/
theorem cubicFactor_second_dvd (n x k : ℕ) [NeZero n] :
    cubicFactor n x k ∣ cubicFactor n (secondSeed n x) k ∧
      Nat.gcd n ((cubicMode n x k) ^ 2 - 3).val ∣ cubicFactor n (secondSeed n x) k := by
  rw [cubicFactor_second_eq, cubicFactor]
  exact ⟨Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _),
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)⟩

/-- The two components exhaust the prime factors of the transformed gcd. -/
theorem cubicFactor_second_iff {n p : ℕ} [NeZero n] (hp : p.Prime) (x k : ℕ) :
    p ∣ cubicFactor n (secondSeed n x) k ↔
      p ∣ cubicFactor n x k ∨ p ∣ Nat.gcd n ((cubicMode n x k) ^ 2 - 3).val := by
  rw [cubicFactor_second_eq, cubicFactor, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff,
    Nat.dvd_gcd_iff, hp.dvd_mul, and_or_left]

/-- The untransformed derivative misses both factors at every tripling level.
The entire orbit lies in 4 → 52 → 37 ↔ 74. -/
theorem cubicFactor_misses_407 (k : ℕ) : cubicFactor 407 4 k = 1 := by
  have h : cubicMode 407 4 k = 4 ∨ cubicMode 407 4 k = 52 ∨
      cubicMode 407 4 k = 37 ∨ cubicMode 407 4 k = 74 := by
    induction k with
    | zero => decide
    | succ j ih =>
      rw [cubicMode]
      rcases ih with he | he | he | he <;> rw [he] <;> decide
  unfold cubicFactor
  rcases h with he | he | he | he <;> rw [he] <;> decide

/-- On the same input and seed, the second harmonic finds 37 on the first tripling. -/
theorem cubicFactor_second_example :
    407 = 11 * 37 ∧ secondSeed 407 4 = 14 ∧ cubicMode 407 4 1 = 52 ∧
    cubicMode 407 (secondSeed 407 4) 1 = 260 ∧
    Nat.gcd 407 ((cubicMode 407 4 1) ^ 2 - 3).val = 37 ∧
    cubicFactor 407 (secondSeed 407 4) 1 = 37 := by decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.secondTrace_critical
#print axioms CompactDualSpectrum.cubicFactor_second_eq
#print axioms CompactDualSpectrum.cubicFactor_second_dvd
#print axioms CompactDualSpectrum.cubicFactor_second_iff
#print axioms CompactDualSpectrum.cubicFactor_misses_407
#print axioms CompactDualSpectrum.cubicFactor_second_example
