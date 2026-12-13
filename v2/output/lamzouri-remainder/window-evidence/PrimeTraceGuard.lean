import PrimeTraceSigns
import PrimeHarmonicP256

/-!
# A two-seed rejection test using the signs at ±2

Each seed with two negative Jacobi symbols must have half-index trace −2
at an odd prime. A failed test certifies compositeness for inputs above
one. Passing gives no primality certificate, even if both seeds were active.
-/

namespace CompactDualSpectrum

open GridComparison

/-- The offsets are taken in the integers before reduction. -/
def traceNegativeSeed (n x : ℕ) : Bool :=
  decide (jacobiSym ((x : ℤ) - 2) n = -1 ∧ jacobiSym ((x : ℤ) + 2) n = -1)

def traceGuardAt (n x : ℕ) : Bool :=
  if traceNegativeSeed n x then decide (traceFast (x : ZMod n) ((n - 1) / 2) = -2)
  else true

/-- Skip the half-index condition in characteristic two. -/
def traceGuard (n : ℕ) : Bool :=
  if n = 2 then true else traceGuardAt n bR.toNat && traceGuardAt n xR

theorem traceGuardAt_prime {n : ℕ} (hp : n.Prime) (hp2 : n ≠ 2) (x : ℕ) :
    traceGuardAt n x = true := by
  haveI : Fact n.Prime := ⟨hp⟩
  rw [traceGuardAt]
  split
  · next h =>
    rw [traceNegativeSeed, decide_eq_true_eq] at h
    rw [decide_eq_true_eq]
    apply trace_negative_half hp2
    · simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using
        ZMod.nonsquare_of_jacobiSym_eq_neg_one h.1
    · simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
        ZMod.nonsquare_of_jacobiSym_eq_neg_one h.2
  · rfl

theorem traceGuard_prime {n : ℕ} (hp : n.Prime) : traceGuard n = true := by
  rw [traceGuard]
  split
  · rfl
  · next h => rw [traceGuardAt_prime hp h, traceGuardAt_prime hp h, Bool.and_self]

theorem traceGuard_active {n : ℕ} (hn : n ≠ 2)
    (hb : traceNegativeSeed n bR.toNat = true) (hx : traceNegativeSeed n xR = true) :
    traceGuard n = true ↔
      traceFast (bR.toNat : ZMod n) ((n - 1) / 2) = -2 ∧
      traceFast (xR : ZMod n) ((n - 1) / 2) = -2 := by
  simp only [traceGuard, if_neg hn, traceGuardAt, hb, hx, if_true, Bool.and_eq_true,
    decide_eq_true_eq]

/-- The concrete P-256 calculation uses no assumption on primality. -/
theorem traceGuard_p256 : traceGuard pR = true := by
  apply (traceGuard_active (by decide +kernel : pR ≠ 2) _ _).mpr
  · exact p256_trace_negative_halves_checked.symm
  · rw [traceNegativeSeed, decide_eq_true_eq]
    exact p256_critical_symbols
  · rw [traceNegativeSeed, decide_eq_true_eq]
    exact p256_generator_symbols

/-- Both signs match at each seed, even in the class 31 modulo 36.
The two half traces are 179 and 425. -/
theorem traceGuard_rejects_5251 :
    5251 = 59 * 89 ∧ Nat.Prime 59 ∧ Nat.Prime 89 ∧ 5251 % 36 = 31 ∧
    traceNegativeSeed 5251 bR.toNat = true ∧ traceNegativeSeed 5251 xR = true ∧
    traceFast (bR.toNat : ZMod 5251) 2625 = 179 ∧
    traceFast (xR : ZMod 5251) 2625 = 425 ∧ traceGuard 5251 = false := by
  have hs : traceNegativeSeed 5251 bR.toNat = true ∧ traceNegativeSeed 5251 xR = true := by
    simp only [traceNegativeSeed, decide_eq_true_eq]
    norm_num [bR, xR]
  refine ⟨rfl, by decide, by decide, rfl, hs.1, hs.2, by decide +kernel, by decide +kernel,
    Bool.eq_false_iff.mpr ?_⟩
  apply (traceGuard_active (by decide) hs.1 hs.2).not.mpr
  decide +kernel

/-- The first seed passes. The second rejects this semiprime. -/
theorem traceGuard_second_rejection :
    25651 = 113 * 227 ∧ Nat.Prime 113 ∧ Nat.Prime 227 ∧
    traceNegativeSeed 25651 bR.toNat = true ∧ traceNegativeSeed 25651 xR = true ∧
    traceGuardAt 25651 bR.toNat = true ∧ traceGuardAt 25651 xR = false ∧
    traceGuard 25651 = false := by
  have hs : traceNegativeSeed 25651 bR.toNat = true ∧ traceNegativeSeed 25651 xR = true := by
    simp only [traceNegativeSeed, decide_eq_true_eq]
    norm_num [bR, xR]
  have hb : traceGuardAt 25651 bR.toNat = true := by
    rw [traceGuardAt, if_pos hs.1, decide_eq_true_eq]
    decide +kernel
  have hx : traceGuardAt 25651 xR = false := by
    rw [traceGuardAt, if_pos hs.2]
    decide +kernel
  refine ⟨rfl, by decide +kernel, by decide +kernel, hs.1, hs.2, hb, hx, ?_⟩
  rw [traceGuard, if_neg (by decide : (25651 : ℕ) ≠ 2), hb, hx, Bool.and_false]

/-- A squarefree composite passes both active tests. -/
theorem traceGuard_pseudoprime :
    9131401 = 2137 * 4273 ∧ Nat.Prime 2137 ∧ Nat.Prime 4273 ∧ ¬ Nat.Prime 9131401 ∧
    traceNegativeSeed 9131401 bR.toNat = true ∧ traceNegativeSeed 9131401 xR = true ∧
    traceGuard 9131401 = true := by
  have hs : traceNegativeSeed 9131401 bR.toNat = true ∧ traceNegativeSeed 9131401 xR = true := by
    simp only [traceNegativeSeed, decide_eq_true_eq]
    norm_num [bR, xR]
  have hc : ¬ Nat.Prime (2137 * 4273) := Nat.not_prime_mul (by decide) (by decide)
  refine ⟨rfl, by decide +kernel, by decide +kernel, hc, hs.1, hs.2, ?_⟩
  rw [traceGuard_active (by decide) hs.1 hs.2]
  decide +kernel

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceGuardAt_prime
#print axioms CompactDualSpectrum.traceGuard_prime
#print axioms CompactDualSpectrum.traceGuard_active
#print axioms CompactDualSpectrum.traceGuard_p256
#print axioms CompactDualSpectrum.traceGuard_rejects_5251
#print axioms CompactDualSpectrum.traceGuard_second_rejection
#print axioms CompactDualSpectrum.traceGuard_pseudoprime
