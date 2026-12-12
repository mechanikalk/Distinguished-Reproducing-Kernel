import PrimePairedStage
import PrimeWeightSearch
import PrimePageTwentyAKS

/-!
# Deterministic primality by paired Fourier modes

The auxiliary modulus is chosen by a finite integer search. The field in
which the reciprocal factors are counted is never constructed at runtime.
-/

namespace CompactDualSpectrum

/-- Every eligible modulus is larger than the weak order threshold.
Checking that prefix up front rejects small factors before the scan. -/
def pairedEarly (n : ℕ) : Bool :=
  aksTrial n (min ((aksBits n - 1) ^ 2) n.sqrt)

theorem pairedEarly_prime {n : ℕ} (hp : n.Prime) : pairedEarly n = true :=
  (aksTrial_iff _ _).mpr fun d hd hb ↦
    (Nat.prime_def_le_sqrt.mp hp).2 d hd (hb.trans (min_le_right _ _))

/-- Complete Boolean decision. The small-divisor and base-two screens
precede the perfect-power test and the search for an auxiliary modulus. -/
def pairedPrime (n : ℕ) : Bool :=
  if hn : 1 < n then
    if hL : 7 ≤ aksBits n then
      aksFastPass n && pairedEarly n &&
        (decide (n.sqrt ≤ (aksBits n - 1) ^ 2) ||
          (aksPowerFree n &&
            (haveI : NeZero (minWeightOrder n) :=
              ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one (minWeightOrder_spec hn hL).1)⟩
             pairedStage n (minWeightOrder n))))
    else aksTrial n n.sqrt
  else false

theorem pairedPrime_iff (n : ℕ) : pairedPrime n = true ↔ n.Prime := by
  unfold pairedPrime
  split
  · next hn =>
    split
    · next hL =>
      obtain ⟨hr, _, hc, ho⟩ := minWeightOrder_spec hn hL
      haveI : NeZero (minWeightOrder n) := ⟨by omega⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.and_eq_true]
      constructor
      · rintro ⟨⟨_, ht⟩, hs | ⟨hf, hs⟩⟩
        · rw [pairedEarly, min_eq_right hs, aksTrial_iff] at ht
          exact Nat.prime_def_le_sqrt.mpr ⟨hn, ht⟩
        · exact (pairedStage_iff hn hL hr hc hf ho).mp hs
      · intro hp
        have hf := aksPowerFree_prime hp
        exact ⟨⟨aksFastPass_prime hp, pairedEarly_prime hp⟩,
          Or.inr ⟨hf, (pairedStage_iff hn hL hr hc hf ho).mpr hp⟩⟩
    · rw [aksTrial_iff, Nat.prime_def_le_sqrt, and_iff_right (show 2 ≤ n from hn)]
  · next hn => exact iff_of_false (by decide) (fun hp ↦ hn hp.one_lt)

def pairedPrimeInt (z : ℤ) : Bool := pairedPrime z.toNat

theorem pairedPrimeInt_iff (z : ℤ) :
    pairedPrimeInt z = true ↔ ∃ p : ℕ, p.Prime ∧ z = (p : ℤ) := by
  rw [pairedPrimeInt, pairedPrime_iff, ← fastPrimeInt_iff, fastPrimeInt, fastPrime_iff]

theorem pairedPrime_iff_page_twenty {n : ℕ} (hn : 1 < n) (r : ℕ) :
    pairedPrime n = true ↔ Polynomial.X ^ r - 1 ∣
      fullResiduePolynomial n - coprimalityPolynomial n :=
  (pairedPrime_iff n).trans (prime_iff_cyclic_fold hn r)

theorem pairedPrime_iff_selected_mode {n b : ℕ} (hn : 1 < n) (ho : Odd n)
    (hl : n.sqrt ≤ b) (hu : b < n) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    pairedPrime n = true ↔
      (coprimalityPolynomial n).eval₂ (Int.castRingHom ℂ) (z ^ b.factorial) = -1 :=
  (pairedPrime_iff n).trans (prime_iff_single_factorial_mode hn ho hl hu hz)

/-- A polynomial upper bound on the selected modulus. -/
theorem paired_search_bound {n : ℕ} (hn : 1 < n) (hL : 7 ≤ aksBits n) :
    minWeightOrder n ≤ scanLimit n (aksBits n ^ 2) :=
  (minWeightOrder_spec hn hL).2.1.trans
    (orderScan_spec hn (Nat.one_le_pow 2 _ (by omega))).2.1

end CompactDualSpectrum

#print axioms CompactDualSpectrum.pairedEarly_prime
#print axioms CompactDualSpectrum.pairedPrime_iff
#print axioms CompactDualSpectrum.pairedPrimeInt_iff
#print axioms CompactDualSpectrum.pairedPrime_iff_page_twenty
#print axioms CompactDualSpectrum.pairedPrime_iff_selected_mode
#print axioms CompactDualSpectrum.paired_search_bound
