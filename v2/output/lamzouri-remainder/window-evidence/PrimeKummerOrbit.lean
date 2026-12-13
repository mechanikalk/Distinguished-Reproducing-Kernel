import PrimePeriodOrbit
import PrimePairedStage

/-!
# A single shift on a Kummer orbit

The roots of `X^d - a` are permuted by multiplication by the powers of a
primitive d-th root of unity. On this entire fibre, the shift by 1 therefore
implies every shift by a Fourier mode. The shift hypothesis must hold on
the entire fibre, as it does when reduced from a polynomial congruence.
-/

namespace CompactDualSpectrum

open PrimeChart

/-- Equality of two prime-field modes is exactly equality of the corresponding
responses on the complex compact circle. The two fields need no comparison map. -/
theorem kummer_mode_iff {K : Type*} [Field K] {d : ℕ} [NeZero d]
    {w : K} (hw : IsPrimitiveRoot w d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (i j : ℕ) :
    w ^ i = w ^ j ↔ modeResponse (ζ ^ i) = modeResponse (ζ ^ j) := by
  have hu := hζ.norm'_eq_one (NeZero.ne d)
  rw [modeResponse_inj (by rw [norm_pow, hu, one_pow]) (by rw [norm_pow, hu, one_pow]),
    (hw.isOfFinOrder (NeZero.ne d)).pow_eq_pow_iff_modEq, ← hw.eq_orderOf,
    (hζ.isOfFinOrder (NeZero.ne d)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]

private theorem kummer_mode_inj {K : Type*} [Field K] {d : ℕ} [NeZero d]
    {w : K} (hw : IsPrimitiveRoot w d) {i j : ℕ} (hi : i < d) (hj : j < d)
    (he : w ^ i = w ^ j) : i = j := by
  have hζ := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  have hu := hζ.norm'_eq_one (NeZero.ne d)
  have h := (kummer_mode_iff hw hζ i j).mp he
  rw [modeResponse_inj (by rw [norm_pow, hu, one_pow]) (by rw [norm_pow, hu, one_pow])] at h
  exact hζ.pow_inj hi hj h

private theorem kummer_mode_fixed {K : Type*} [Field K] {n d : ℕ}
    (hn : 1 < n) (hn1 : d ∣ n - 1) {b : K} (hb : b ^ d = 1) : b ^ n = b := by
  obtain ⟨m, hm⟩ := hn1
  have e : n = d * m + 1 := by omega
  rw [e, pow_succ, pow_mul, hb, one_pow, one_mul]

/-- Pull the unit shift back along multiplication by the inverse of a mode. -/
theorem kummer_mode_shift {K : Type*} [Field K] {n d : ℕ} [NeZero d]
    (hn : 1 < n) (hn1 : d ∣ n - 1) {a b x : K} (hb : b ^ d = 1) (hx : x ^ d = a)
    (hs : ∀ y : K, y ^ d = a → (y + 1) ^ n = y ^ n + 1) :
    (x + b) ^ n = x ^ n + b := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne d)] at hb
    exact zero_ne_one hb
  have h := hs (x / b) (by rw [div_pow, hx, hb, div_one])
  calc
    (x + b) ^ n = ((x / b + 1) * b) ^ n := by rw [add_mul, div_mul_cancel₀ _ hb0, one_mul]
    _ = x ^ n + b := by
      rw [mul_pow, h, div_pow, kummer_mode_fixed hn hn1 hb, add_mul,
        div_mul_cancel₀ _ hb0, one_mul]

/-- A Kummer rotation by a primitive prime-field mode and one uniform
shift exclude composite inputs with at least two distinct prime factors. -/
theorem kummer_orbit_contradiction {K : Type*} [Field K] {n p q d : ℕ} [NeZero d]
    [CharP K p] (hn : 1 < n) (h32 : 32 ≤ aksBits n) (hd : (aksBits n - 1) ^ 2 < 3 * d)
    (hp : p.Prime) (hnq : n = p * q) (hpow : ¬ ∃ k : ℕ, n = p ^ k)
    (a w : ℕ) (hw : IsPrimitiveRoot (w : K) d) {z : K} (hz0 : z ≠ 0)
    (hz : z ^ d = (a : K)) (hn1 : d ∣ n - 1) (hstep : z ^ n = z * (w : K))
    (hs : ∀ x : K, x ^ d = (a : K) → (x + 1) ^ n = x ^ n + 1) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hfix (b : ℕ) : (b : K) ^ p = b := map_natCast (frobenius K p) b
  let f (i : ZMod d) := z * (w : K) ^ i.val
  have hfd (i : ZMod d) : (f i) ^ d = (a : K) := by
    unfold f
    rw [mul_pow, hz, pow_right_comm, hw.pow_eq_one, one_pow, mul_one]
  have hinj : Function.Injective f := by
    intro i j he
    exact ZMod.val_injective d (kummer_mode_inj hw i.val_lt j.val_lt (mul_left_cancel₀ hz0 he))
  have hmove (i : ZMod d) (j : ℕ) : f (i + j) = f i * (w : K) ^ j := by
    have he : (i + j).val = (i.val + j) % d := by
      rw [← ZMod.val_natCast d (i.val + j), Nat.cast_add, ZMod.natCast_zmod_val]
    unfold f
    rw [he, ← pow_eq_pow_mod (i.val + j) hw.pow_eq_one, pow_add, mul_assoc]
  have hfn (i : ZMod d) : (f i) ^ n = f (i + 1) := by
    have h := hmove i 1
    rw [Nat.cast_one, pow_one] at h
    rw [h]
    unfold f
    rw [mul_pow, hstep, pow_right_comm (w : K) _ n,
      kummer_mode_fixed hn hn1 hw.pow_eq_one, mul_right_comm]
  have ht : (z ^ p / z) ^ d = 1 := by
    rw [div_pow, pow_right_comm, hz, hfix, div_self (hz ▸ pow_ne_zero d hz0)]
  obtain ⟨t, _, he⟩ := hw.eq_pow_of_pow_eq_one ht
  have hzstep : z ^ p = z * (w : K) ^ t := by rw [he, mul_div_cancel₀ _ hz0]
  have hf (i : ZMod d) : (f i) ^ p = f (i + t) := by
    rw [hmove]
    unfold f
    rw [mul_pow, hzstep, pow_right_comm (w : K) _ p, hfix, mul_right_comm]
  refine period_orbit_contradiction_of_reps hn h32 hd hp hnq hpow
    (fun j => w ^ j) ?_ f hinj t hf ?_
  · have hL : n < 2 ^ aksBits n := Nat.lt_log2_self
    have hdeg := (period_budget hn hL h32 hd).1
    have hk : periodChecks (aksBits n) d < d := by omega
    intro i hi j hj heq
    simp only [Nat.cast_pow] at heq
    exact kummer_mode_inj hw ((Set.mem_Iio.mp hi).trans hk) ((Set.mem_Iio.mp hj).trans hk) heq
  · intro j _ i
    rw [Nat.cast_pow, ← hfn]
    exact kummer_mode_shift hn hn1 (by rw [pow_right_comm, hw.pow_eq_one, one_pow]) (hfd i) hs

end CompactDualSpectrum

#print axioms CompactDualSpectrum.kummer_mode_iff
#print axioms CompactDualSpectrum.kummer_mode_shift
#print axioms CompactDualSpectrum.kummer_orbit_contradiction
