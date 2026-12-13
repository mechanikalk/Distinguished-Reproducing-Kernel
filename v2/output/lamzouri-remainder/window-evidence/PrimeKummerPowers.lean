import PrimePairedStage

/-!
# Power exclusion with bounded operands

Each root comparison uses one multiplication per exponent unit. The
accumulator saturates at n + 1, preserving comparisons with n, and the
type of the base enforces its bound at every step of the bisection.
The second component counts these multiplications only.
-/

namespace CompactDualSpectrum

/-- Value and multiplication count, with saturation after every product. -/
def kummerCapped (n : ℕ) (x : Fin (n + 1)) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let r := kummerCapped n x k
    (min (r.1 * x.val) (n + 1), r.2 + 1)

theorem kummerCapped_eq (n : ℕ) (x : Fin (n + 1)) (k : ℕ) :
    kummerCapped n x k = (min (x.val ^ k) (n + 1), k) := by
  induction k with
  | zero => simp [kummerCapped]
  | succ k ih =>
    simp only [kummerCapped, ih, pow_succ]
    by_cases hx : x.val = 0
    · simp [hx]
    rw [← Nat.mul_min_mul_right, min_assoc, min_eq_right
      (Nat.le_mul_of_pos_right (n + 1) (Nat.pos_of_ne_zero hx))]

/-- A bound on each product before saturation. -/
theorem kummerCapped_product_le {n : ℕ} (x : Fin (n + 1)) (k : ℕ) :
    (kummerCapped n x k).1 * x.val ≤ (n + 1) * n := by
  rw [kummerCapped_eq]
  exact Nat.mul_le_mul (min_le_right _ _) (Nat.le_of_lt_succ x.isLt)

/-- Even the product before saturation fits in twice the input bit length. -/
theorem kummerCapped_product_bits {n : ℕ} (x : Fin (n + 1)) (k : ℕ) :
    (kummerCapped n x k).1 * x.val < 2 ^ (2 * aksBits n) := by
  have h : n < 2 ^ aksBits n := Nat.lt_log2_self
  rw [two_mul, pow_add]
  exact (kummerCapped_product_le x k).trans_lt
    (Nat.mul_lt_mul_of_le_of_lt (Nat.succ_le_of_lt h) h (Nat.two_pow_pos _))

private def kummerBisect (n k : ℕ) : (fuel lo hi : ℕ) → lo ≤ n → hi ≤ n + 1 → Bool × ℕ
  | 0, lo, _, hlo, _ =>
    let r := kummerCapped n ⟨lo, Nat.lt_succ_of_le hlo⟩ k
    (r.1 == n, r.2)
  | fuel + 1, lo, hi, hlo, hhi =>
    let mid := (lo + hi) / 2
    have hm : mid ≤ n := by unfold mid; omega
    let r := kummerCapped n ⟨mid, Nat.lt_succ_of_le hm⟩ k
    let next := if r.1 ≤ n then kummerBisect n k fuel mid hi hm hhi
      else kummerBisect n k fuel lo mid hlo (Nat.le_succ_of_le hm)
    (next.1, r.2 + next.2)

private theorem kummerBisect_spec {n k fuel lo hi : ℕ} (hk : 0 < k)
    (hlo : lo ≤ n) (hhi : hi ≤ n + 1) (hl : lo ^ k ≤ n) (hu : n < hi ^ k)
    (hw : hi ≤ lo + 2 ^ fuel) :
    ((kummerBisect n k fuel lo hi hlo hhi).1 = true ↔ ∃ x : ℕ, x ^ k = n) ∧
    (kummerBisect n k fuel lo hi hlo hhi).2 = k * (fuel + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [kummerBisect, kummerCapped_eq, beq_iff_eq, min_eq_left
      (Nat.le_succ_of_le hl)]
    refine ⟨⟨fun h => ⟨lo, h⟩, ?_⟩, by simp⟩
    rintro ⟨x, hx⟩
    have hxl := (Nat.pow_le_pow_iff_left hk.ne').mp (hl.trans_eq hx.symm)
    have hxu := (Nat.pow_lt_pow_iff_left hk.ne').mp (hx.trans_lt hu)
    rw [pow_zero] at hw
    rwa [show lo = x by omega]
  | succ fuel ih =>
    rw [pow_succ] at hw
    simp only [kummerBisect, kummerCapped_eq]
    split
    · next hm =>
        obtain ⟨ha, hc⟩ := ih (lo := (lo + hi) / 2) (by omega) hhi (by omega) hu (by omega)
        exact ⟨ha, by rw [hc]; ring⟩
    · next hm =>
        obtain ⟨ha, hc⟩ := ih (hi := (lo + hi) / 2) hlo (by omega) hl (by omega) (by omega)
        exact ⟨ha, by rw [hc]; ring⟩

private def kummerExactPower (n k : ℕ) : Bool × ℕ :=
  kummerBisect n k (aksBits n) 0 (n + 1) (Nat.zero_le _) le_rfl

private theorem kummerExactPower_eq (n k : ℕ) (hk : 0 < k) :
    kummerExactPower n k = (aksExactPower n k, k * (aksBits n + 1)) := by
  have h := kummerBisect_spec (fuel := aksBits n) hk (Nat.zero_le n) le_rfl
    (by rw [zero_pow hk.ne']; exact Nat.zero_le _)
    (lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow hk.ne' _))
    (by rw [Nat.zero_add]; exact Nat.lt_log2_self)
  exact Prod.ext (Bool.eq_iff_iff.mpr (h.1.trans (aksExactPower_iff hk).symm)) h.2

private def kummerSweep (n : ℕ) : List ℕ → Bool × ℕ
  | [] => (true, 0)
  | i :: is =>
    let r := kummerExactPower n (i + 2)
    let tail := kummerSweep n is
    ((r.1 != true) && tail.1, r.2 + tail.2)

/-- Test exponents from 2 through the input bit length. -/
def kummerPowerFree (n : ℕ) : Bool × ℕ :=
  kummerSweep n (List.range (aksBits n - 1))

theorem kummerPowerFree_eq (n : ℕ) : (kummerPowerFree n).1 = aksPowerFree n := by
  unfold kummerPowerFree aksPowerFree
  induction List.range (aksBits n - 1) with
  | nil => rfl
  | cons i is ih =>
    simp only [kummerSweep, kummerExactPower_eq n (i + 2) (by omega), ih, List.all_cons]

private theorem kummerSweep_le (n : ℕ) (xs : List ℕ)
    (h : ∀ i ∈ xs, i + 2 ≤ aksBits n) :
    (kummerSweep n xs).2 ≤ xs.length * (aksBits n * (aksBits n + 1)) := by
  induction xs with
  | nil => simp [kummerSweep]
  | cons i is ih =>
    simp only [kummerSweep, kummerExactPower_eq n (i + 2) (by omega), List.length_cons]
    rw [Nat.succ_mul is.length, add_comm]
    exact Nat.add_le_add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
      (Nat.mul_le_mul_right _ (h i List.mem_cons_self))

theorem kummerPowerFree_le (n : ℕ) : (kummerPowerFree n).2 ≤ 2 * (aksBits n) ^ 3 := by
  have hL : 1 ≤ aksBits n := Nat.succ_pos _
  have h := kummerSweep_le n (List.range (aksBits n - 1))
    (fun i hi => by rw [List.mem_range] at hi; omega)
  rw [List.length_range] at h
  calc
    (kummerPowerFree n).2 ≤ (aksBits n - 1) * (aksBits n * (aksBits n + 1)) := h
    _ ≤ aksBits n * (aksBits n * (2 * aksBits n)) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * (aksBits n) ^ 3 := by ring

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummerCapped_eq
#print axioms CompactDualSpectrum.kummerCapped_product_le
#print axioms CompactDualSpectrum.kummerCapped_product_bits
#print axioms CompactDualSpectrum.kummerPowerFree_eq
#print axioms CompactDualSpectrum.kummerPowerFree_le
