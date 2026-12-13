import PrimeTraceShort
import PrimeTraceRadix
import PrimeTraceStrip
import PrimeTraceSeedBudget

/-!
# Short deterministic search with a large prime factor of n − 1

Write n − 1 = m q, with q a known prime exceeding the square root of n.
A single split trace escaping at m certifies q in every residue group.
The search limit depends on the bit length of the cofactor m. There is
no need to factor m.

The charge reserves both trace calls for every base probed and charges
the square of the input bit length per ring multiplication. It excludes
factor discovery, primality of q, gcds and base setup.
-/

namespace CompactDualSpectrum

def traceLargeLimit (n m : ℕ) : ℕ :=
  min (n - 1) (4096 * (2 * aksBits m) ^ 2)

/-- The second argument of the loop state counts completed probes. -/
private def traceLargeLoop (n q : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, i => (false, i)
  | fuel + 1, i =>
    if (i + 1).Coprime n ∧ traceRadixCheck n (traceSplitSeed n (i + 1)) (n - 1) q = true
    then (true, i + 1)
    else traceLargeLoop n q fuel (i + 1)

def traceLargeResult (n m q : ℕ) : Bool × ℕ := traceLargeLoop n q (traceLargeLimit n m) 0

def traceLarge (n m q : ℕ) : Bool := (traceLargeResult n m q).1

def traceLargeProbes (n m q : ℕ) : ℕ := (traceLargeResult n m q).2

private theorem traceLargeLoop_iff (n q fuel i : ℕ) :
    (traceLargeLoop n q fuel i).1 = true ↔ ∃ a : ℕ, i < a ∧ a ≤ i + fuel ∧
      a.Coprime n ∧ traceRadixCheck n (traceSplitSeed n a) (n - 1) q = true := by
  induction fuel generalizing i with
  | zero =>
    rw [traceLargeLoop]
    exact iff_of_false (by simp) (by rintro ⟨_, _, _, _⟩; omega)
  | succ fuel ih =>
    rw [traceLargeLoop]
    split
    · next h => exact iff_of_true rfl ⟨i + 1, by omega, by omega, h⟩
    · next h =>
      rw [ih]
      constructor
      · rintro ⟨a, ha, hb, ht⟩
        exact ⟨a, by omega, by omega, ht⟩
      · rintro ⟨a, ha, hb, ht⟩
        have hne : a ≠ i + 1 := by rintro rfl; exact h ht
        exact ⟨a, by omega, by omega, ht⟩

theorem traceLarge_witness (n m q : ℕ) :
    traceLarge n m q = true ↔ ∃ a : ℕ, 0 < a ∧ a ≤ traceLargeLimit n m ∧
      a.Coprime n ∧ traceRadixCheck n (traceSplitSeed n a) (n - 1) q = true := by
  rw [traceLarge, traceLargeResult, traceLargeLoop_iff, Nat.zero_add]

theorem traceLarge_iff {n m q : ℕ} (hn : 5 ≤ n) (he : m * q = n - 1)
    (hq : q.Prime) (hs : n.sqrt < q) : traceLarge n m q = true ↔ n.Prime := by
  haveI : NeZero n := ⟨by omega⟩
  rw [traceLarge_witness]
  constructor
  · rintro ⟨a, _, _, hc, ht⟩
    by_contra hcomp
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hle : n.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by
      rw [← sq]
      exact Nat.minFac_sq_le_self (by omega) hcomp)
    have hd : q ∣ n - 1 := he ▸ dvd_mul_left q m
    have hqdiv : q ∣ n.minFac - 1 := by
      apply traceRadix_split_dvd hd _ hp (Nat.minFac_dvd n)
      intro p hpr hpd
      rw [(Nat.prime_dvd_prime_iff_eq hpr hq).mp hpd]
      exact ⟨a, hc, ht⟩
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqdiv
    omega
  · intro hp
    haveI : Fact n.Prime := ⟨hp⟩
    have hm : 0 < m := by
      by_contra! hm
      rw [show m = 0 by omega, zero_mul] at he
      omega
    have hsmall : m ≤ n.sqrt := by
      by_contra! hlt
      have hh : (n.sqrt + 1) * (n.sqrt + 1) ≤ m * q := Nat.mul_le_mul hlt hs
      have hgt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
      omega
    obtain ⟨a, ha, han, hb, hmiss⟩ := trace_short_escape hn hm hsmall
    have hc := (Nat.coprime_of_lt_prime ha.ne' han hp).symm
    refine ⟨a, ha, le_min (by omega) hb, hc, ?_⟩
    have heq : (n - 1) / q = m := by rw [← he, Nat.mul_div_cancel _ hq.pos]
    rw [traceRadixCheck_iff, heq, traceSplit_return ha han, isUnit_iff_ne_zero,
      sub_ne_zero, ne_eq, traceSplit_return ha han]
    exact ⟨ZMod.pow_card_sub_one_eq_one (traceSplitSeed_lift hc (dvd_refl n)).1, hmiss⟩

theorem traceLargeProbes_le (n m q : ℕ) : traceLargeProbes n m q ≤ traceLargeLimit n m := by
  have aux (fuel i : ℕ) : (traceLargeLoop n q fuel i).2 ≤ i + fuel := by
    induction fuel generalizing i with
    | zero => exact le_rfl
    | succ fuel ih =>
      rw [traceLargeLoop]
      split
      · simp only; omega
      · exact (ih (i + 1)).trans (by omega)
  simpa only [traceLargeProbes, Nat.zero_add] using aux (traceLargeLimit n m) 0

/-- The two ladder product counts do not depend on the split seed. -/
def traceLargePairProducts (n q : ℕ) : ℕ :=
  traceFastProducts (0 : ZMod n) (n - 1) + traceFastProducts (0 : ZMod n) ((n - 1) / q)

theorem traceLargePairProducts_eq (n q : ℕ) (x : ZMod n) :
    traceFastProducts x (n - 1) + traceFastProducts x ((n - 1) / q) =
      traceLargePairProducts n q := by
  simp only [traceLargePairProducts, traceFastProducts_eq]

def traceLargeWork (n m q : ℕ) : ℕ :=
  traceLargeProbes n m q * traceLargePairProducts n q * aksBits n ^ 2

theorem traceLargeWork_le (n m q : ℕ) :
    traceLargeWork n m q ≤ 65536 * aksBits m ^ 2 * aksBits n ^ 3 := by
  have hp := (traceLargeProbes_le n m q).trans (min_le_right _ _)
  have hc : traceLargePairProducts n q ≤ 4 * aksBits n := by
    have h := Nat.sub_le n 1
    have h1 := traceFastProducts_le_of_le (0 : ZMod n) h
    have h2 := traceFastProducts_le_of_le (0 : ZMod n) ((Nat.div_le_self _ q).trans h)
    unfold traceLargePairProducts aksBits
    omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hc)).trans (le_of_eq (by ring))

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceLarge_witness
#print axioms CompactDualSpectrum.traceLarge_iff
#print axioms CompactDualSpectrum.traceLargeProbes_le
#print axioms CompactDualSpectrum.traceLargePairProducts_eq
#print axioms CompactDualSpectrum.traceLargeWork_le
