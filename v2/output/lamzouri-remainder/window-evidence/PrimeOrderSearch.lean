import PrimeUniversalOrder
import Mathlib.Data.Nat.ModEq

namespace CompactDualSpectrum

def aksBits (n : ℕ) : ℕ := n.log2 + 1

def aksThreshold (n : ℕ) : ℕ := (2 * aksBits n + 1) ^ 2

def aksLimit (n : ℕ) : ℕ :=
  2 * (aksBits n * (4 * (aksBits n + aksThreshold n ^ 2) + aksThreshold n ^ 2))

theorem aks_bits_bound (n : ℕ) : n ≤ 2 ^ aksBits n := Nat.lt_log2_self.le

/-- Bisect the half-open interval [lo, hi), keeping the floor of the kth root inside.
Each recursive call consumes one bit of the search budget. -/
private def powerSearch (n k lo hi : ℕ) : ℕ → Bool
  | 0 => lo ^ k == n
  | fuel + 1 =>
    let mid := (lo + hi) / 2
    if mid ^ k ≤ n then powerSearch n k mid hi fuel else powerSearch n k lo mid fuel

private theorem powerSearch_iff {n k lo hi fuel : ℕ} (hk : 0 < k)
    (hl : lo ^ k ≤ n) (hu : n < hi ^ k) (hw : hi ≤ lo + 2 ^ fuel) :
    powerSearch n k lo hi fuel = true ↔ ∃ x : ℕ, x ^ k = n := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [powerSearch, beq_iff_eq]
    refine ⟨fun h => ⟨lo, h⟩, ?_⟩
    rintro ⟨x, hx⟩
    have hxl := (Nat.pow_le_pow_iff_left hk.ne').mp (hl.trans_eq hx.symm)
    have hxu := (Nat.pow_lt_pow_iff_left hk.ne').mp (hx.trans_lt hu)
    rw [pow_zero] at hw
    rwa [show lo = x by omega]
  | succ fuel ih =>
    rw [pow_succ] at hw
    simp only [powerSearch]
    split
    · next h => exact ih h hu (by omega)
    · next h => exact ih hl (lt_of_not_ge h) (by omega)

/-- Test for an exact kth power with exactly one bisection per input bit. -/
def aksExactPower (n k : ℕ) : Bool := powerSearch n k 0 (n + 1) (aksBits n)

theorem aksExactPower_iff {n k : ℕ} (hk : 0 < k) :
    aksExactPower n k = true ↔ ∃ x : ℕ, x ^ k = n := by
  apply powerSearch_iff hk
  · rw [zero_pow hk.ne']
    exact Nat.zero_le _
  · exact lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow hk.ne' _)
  · rw [Nat.zero_add]
    exact Nat.lt_log2_self

/-- Check exponents 2 through the bit length. -/
def aksPowerFree (n : ℕ) : Bool :=
  (List.range (aksBits n - 1)).all fun i => aksExactPower n (i + 2) != true

theorem aksPowerFree_prime {n : ℕ} (hp : n.Prime) : aksPowerFree n = true := by
  rw [aksPowerFree, List.all_eq_true]
  intro i _
  rw [bne_iff_ne, ne_eq, aksExactPower_iff (by omega : 0 < i + 2)]
  rintro ⟨_, heq⟩
  have := (hp.pow_eq_iff.mp heq).2
  omega

theorem aksPowerFree_not_pow {n p : ℕ} (hp : p.Prime) (hlt : p < n)
    (hf : aksPowerFree n = true) : ¬ ∃ k : ℕ, n = p ^ k := by
  rintro ⟨k, hk⟩
  have hp2 := hp.two_le
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · rw [pow_zero] at hk
      omega
    · rw [pow_one] at hk
      omega
    · omega
  have hkL : k ≤ n.log2 := (Nat.le_log2 (by omega)).mpr
    (hk.symm ▸ Nat.pow_le_pow_left hp2 k)
  rw [aksPowerFree, List.all_eq_true] at hf
  have hbad := hf (k - 2) (List.mem_range.mpr (by unfold aksBits; omega))
  rw [bne_iff_ne, ne_eq, Nat.sub_add_cancel hk2, aksExactPower_iff (by omega : 0 < k)] at hbad
  exact hbad ⟨p, hk.symm⟩

/-- Starting at a residue v, advance by multiplication modulo r.
Stop at the first occurrence of 1. -/
private def avoidOne (base r v : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    let next := (v * base) % r
    next != 1 && avoidOne base r next d

private theorem avoidOne_spec {n r : ℕ} (hn : 1 < n) (hr : 1 < r) (a d : ℕ) :
    avoidOne (n % r) r (n ^ a % r) d = true ↔
      ∀ k : ℕ, a < k → k ≤ a + d → ¬ r ∣ n ^ k - 1 := by
  induction d generalizing a with
  | zero =>
    exact ⟨fun _ _ _ _ => by omega, fun _ => rfl⟩
  | succ d ih =>
    have hstep : n ^ (a + 1) % r ≠ 1 ↔ ¬ r ∣ n ^ (a + 1) - 1 := by
      rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega)), Nat.ModEq,
        Nat.mod_eq_of_lt hr, eq_comm]
    simp only [avoidOne, Bool.and_eq_true, bne_iff_ne, ← Nat.mul_mod, ← pow_succ]
    rw [hstep, ih]
    constructor
    · rintro ⟨h, ht⟩ k hlo hhi
      rcases eq_or_ne k (a + 1) with rfl | hne
      · exact h
      · exact ht k (by omega) (by omega)
    · exact fun h => ⟨h _ (by omega) (by omega), fun k hk hkd => h k (by omega) (by omega)⟩

/-- A bounded, ascending scan. Its last value is guaranteed to suffice by the caller. -/
private def firstPassing (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | fuel + 1 => if test start then start else firstPassing test (start + 1) fuel

private theorem firstPassing_spec {test : ℕ → Bool} {start fuel x : ℕ}
    (hl : start ≤ x) (hu : x ≤ start + fuel) (hx : test x = true) :
    start ≤ firstPassing test start fuel ∧ firstPassing test start fuel ≤ x ∧
      test (firstPassing test start fuel) = true := by
  induction fuel generalizing start with
  | zero =>
    obtain rfl : x = start := by omega
    exact ⟨le_rfl, le_rfl, hx⟩
  | succ fuel ih =>
    rw [firstPassing]
    split
    · exact ⟨le_rfl, hl, by assumption⟩
    · next h =>
      have hne : start ≠ x := fun hEq => h (hEq.symm ▸ hx)
      have ht := ih (start := start + 1) (by omega) (by omega)
      exact ⟨le_trans (Nat.le_succ _) ht.1, ht.2⟩

def passesAt (n D r : ℕ) : Bool :=
  decide (n.Coprime r) && avoidOne (n % r) r 1 D

theorem passesAt_spec {n r : ℕ} (hn : 1 < n) (hr : 1 < r) (D : ℕ) :
    passesAt n D r = true ↔ n.Coprime r ∧
      ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1 := by
  rw [passesAt, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr_right fun _ ↦ by
    simpa only [pow_zero, Nat.mod_eq_of_lt hr, Nat.zero_add] using avoidOne_spec hn hr 0 D

def scanLimit (n D : ℕ) : ℕ :=
  2 * (aksBits n * (4 * (aksBits n + D ^ 2) + D ^ 2))

/-- First coprime modulus with no return through D. -/
def orderScan (n D : ℕ) : ℕ :=
  firstPassing (passesAt n D) 2 (scanLimit n D - 2)

theorem orderScan_spec {n D : ℕ} (hn : 1 < n) (hD : 1 ≤ D) :
    1 < orderScan n D ∧ orderScan n D ≤ scanLimit n D ∧ n.Coprime (orderScan n D) ∧
      ∀ k : ℕ, 0 < k → k ≤ D → ¬ orderScan n D ∣ n ^ k - 1 := by
  obtain ⟨r, hr, hrL, hc, hpass⟩ := exists_coprime_order_modulus hn (aks_bits_bound n) hD
  change r ≤ scanLimit n D at hrL
  have ha := (passesAt_spec hn hr D).mpr ⟨hc, hpass⟩
  obtain ⟨hl, hu, ht⟩ := firstPassing_spec (start := 2) (fuel := scanLimit n D - 2)
    hr (by omega) ha
  exact ⟨hl, hu.trans hrL, (passesAt_spec hn hl D).mp ht⟩

theorem orderScan_min {n D r : ℕ} (hn : 1 < n) (hD : 1 ≤ D) (hr : 1 < r)
    (hc : n.Coprime r) (ho : ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1) :
    orderScan n D ≤ r := by
  by_cases h : r ≤ scanLimit n D
  · exact (firstPassing_spec (start := 2) (fuel := scanLimit n D - 2) hr
      (by omega) ((passesAt_spec hn hr D).mpr ⟨hc, ho⟩)).2.1
  exact (orderScan_spec hn hD).2.1.trans (le_of_not_ge h)

/-- The original full-batch test uses the larger threshold. -/
def aksOrder (n : ℕ) : ℕ := orderScan n (aksThreshold n)

theorem aksOrder_spec {n : ℕ} (hn : 1 < n) :
    1 < aksOrder n ∧ aksOrder n ≤ aksLimit n ∧ n.Coprime (aksOrder n) ∧
      ∀ k : ℕ, 0 < k → k ≤ aksThreshold n → ¬ aksOrder n ∣ n ^ k - 1 :=
  orderScan_spec hn (Nat.one_le_pow _ _ (Nat.succ_pos _))

end CompactDualSpectrum

#print axioms CompactDualSpectrum.aks_bits_bound
#print axioms CompactDualSpectrum.aksExactPower_iff
#print axioms CompactDualSpectrum.aksPowerFree_prime
#print axioms CompactDualSpectrum.aksPowerFree_not_pow
#print axioms CompactDualSpectrum.orderScan_spec
#print axioms CompactDualSpectrum.orderScan_min
#print axioms CompactDualSpectrum.aksOrder_spec
