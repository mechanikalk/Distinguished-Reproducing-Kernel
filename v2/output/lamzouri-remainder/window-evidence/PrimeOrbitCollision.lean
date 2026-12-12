import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt

/-!
The two-generator orbit used in the AKS counting argument. Distinct exponent
pairs give distinct integers unless the candidate is a power of the prime.
Reduction modulo `r` forces a collision in a square of bounded exponents.
-/

namespace CompactDualSpectrum

/-- All residues generated multiplicatively by `n` and `p`, including one. -/
def primePowerOrbit (n p r : ℕ) : Set (ZMod r) :=
  Set.range (fun ij : ℕ × ℕ ↦ ((n ^ ij.1 * p ^ ij.2 : ℕ) : ZMod r))

/-- Cancelling the smaller power of `n` would force `n` to divide a power of `p`. -/
private theorem pair_injective {n p : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hpow : ¬ ∃ k : ℕ, n = p ^ k) {i j u v : ℕ}
    (he : n ^ i * p ^ j = n ^ u * p ^ v) : i = u ∧ j = v := by
  have hnpos : 0 < n := by omega
  have no_lt {a b c d : ℕ} (hab : a < b) (h : n ^ a * p ^ c = n ^ b * p ^ d) : False := by
    have hd : n ∣ p ^ c := by
      rw [← Nat.add_sub_of_le hab.le, pow_add, mul_assoc] at h
      rw [Nat.mul_left_cancel (Nat.pow_pos hnpos) h]
      exact dvd_mul_of_dvd_left (dvd_pow_self n (Nat.sub_pos_of_lt hab).ne') _
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact hpow ⟨k, hk⟩
  have hi : i = u := by
    rcases lt_trichotomy i u with h | h | h
    · exact (no_lt h he).elim
    · exact h
    · exact (no_lt h he.symm).elim
  subst u
  exact ⟨rfl, (Nat.pow_right_inj hp.one_lt).mp (Nat.mul_left_cancel (Nat.pow_pos hnpos) he)⟩

/-- For orbit size `T`, the square of side `⌊√T⌋ + 1` contains a pair
with equal residues and distinct integer values bounded by `n ^ (2 * ⌊√T⌋)`. -/
theorem primePowerOrbit_collision {n p r : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hpow : ¬ ∃ k : ℕ, n = p ^ k) (hr : 1 < r) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ^ (2 * (primePowerOrbit n p r).ncard.sqrt) ∧
      (a : ZMod r) = (b : ZMod r) ∧ (∃ i j : ℕ, a = n ^ i * p ^ j) ∧
      (∃ i j : ℕ, b = n ^ i * p ^ j) := by
  classical
  haveI : NeZero r := ⟨by omega⟩
  have hnpos : 0 < n := by omega
  let T := (primePowerOrbit n p r).ncard
  let I := Fin (T.sqrt + 1)
  let v : I × I → ℕ := fun x ↦ n ^ x.1.val * p ^ x.2.val
  let f : I × I → primePowerOrbit n p r :=
    fun x ↦ ⟨(v x : ZMod r), (x.1.val, x.2.val), rfl⟩
  have hc : Fintype.card (primePowerOrbit n p r) < Fintype.card (I × I) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_prod]
    simp only [I, Fintype.card_fin]
    exact Nat.lt_succ_sqrt T
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hv : v x ≠ v y := by
    intro h
    obtain ⟨h₁, h₂⟩ := pair_injective hn hp hpow h
    exact hne (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  have hmod : (v x : ZMod r) = (v y : ZMod r) := congrArg Subtype.val he
  have hrep (w : I × I) : ∃ i j : ℕ, v w = n ^ i * p ^ j := ⟨w.1.val, w.2.val, rfl⟩
  have hb (w : I × I) : v w ≤ n ^ (2 * T.sqrt) := by
    calc
      v w ≤ n ^ w.1.val * n ^ w.2.val :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hnpos hpn) _)
      _ ≤ _ := by
        rw [← pow_add, two_mul]
        exact Nat.pow_le_pow_right hnpos (Nat.add_le_add
          (Nat.le_of_lt_succ w.1.isLt) (Nat.le_of_lt_succ w.2.isLt))
  rcases lt_or_gt_of_ne hv with h | h
  · exact ⟨v x, v y, h, hb y, hmod, hrep x, hrep y⟩
  · exact ⟨v y, v x, h, hb x, hmod.symm, hrep y, hrep x⟩

/-- If no exponent from one through `D` returns one, the powers with
exponents zero through `D` contribute `D + 1` distinct residues. -/
theorem lt_primePowerOrbit_ncard {n p r D : ℕ} (hn : 1 < n) (hr : 1 < r)
    (hcop : n.Coprime r) (hord : ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1) :
    D < (primePowerOrbit n p r).ncard := by
  haveI : NeZero r := ⟨by omega⟩
  let f : Fin (D + 1) → primePowerOrbit n p r :=
    fun i ↦ ⟨(n : ZMod r) ^ i.val, (i.val, 0), by simp⟩
  have hunit := (ZMod.isUnit_iff_coprime n r).mpr hcop
  have no_lt {i j : Fin (D + 1)} (hlt : i.val < j.val) (he : f i = f j) : False := by
    have he' : (n : ZMod r) ^ i.val = (n : ZMod r) ^ j.val := congrArg Subtype.val he
    have hpow : (n : ZMod r) ^ (j.val - i.val) = 1 := by
      apply (hunit.pow i.val).mul_left_cancel
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, he']
    apply hord (j.val - i.val) (by omega) (by omega)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
      Nat.cast_pow, Nat.cast_one, hpow, sub_self]
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (no_lt h he).elim
    · exact h
    · exact (no_lt h he.symm).elim
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  exact hc

theorem le_primePowerOrbit_ncard {n p r D : ℕ} (hn : 1 < n) (hr : 1 < r)
    (hcop : n.Coprime r) (hord : ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1) :
    D ≤ (primePowerOrbit n p r).ncard :=
  (lt_primePowerOrbit_ncard hn hr hcop hord).le

end CompactDualSpectrum

#print axioms CompactDualSpectrum.primePowerOrbit_collision
#print axioms CompactDualSpectrum.lt_primePowerOrbit_ncard
#print axioms CompactDualSpectrum.le_primePowerOrbit_ncard
