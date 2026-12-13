import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# A nonvanishing subsequence for a second-order recurrence over ℚ₃

Use whichever of T² and D has larger 3-adic norm as a scale L.
The normalized sequence sₙ/(s₀ Lⁿ) has coefficients in ℤ₃. One of
u = T²/L and v = D/L equals 1. This leaves five pairs modulo 3,
and the initial state (1, u-v) returns after twelve transitions
in all five cases.
-/

namespace CompactDualSpectrum.Transport

private def transition (u v : ZMod 3) (p : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (p.2, (u - 2*v)*p.2 - v^2*p.1)

private theorem return_mod_three : ∀ u v : ZMod 3, u = 1 ∨ v = 1 →
    (transition u v)^[12] (1, u-v) = (1, u-v) := by
  decide

private noncomputable def normalized (u v : ℤ_[3]) : ℕ → ℤ_[3]
  | 0 => 1
  | 1 => u-v
  | n+2 => (u-2*v) * normalized u v (n+1) - v^2 * normalized u v n

private theorem normalized_nonzero (u v : ℤ_[3]) (h : u = 1 ∨ v = 1) (k : ℕ) :
    normalized u v (12*k) ≠ 0 := by
  let r := PadicInt.toZMod (p := 3)
  have hr : r u = 1 ∨ r v = 1 := by
    rcases h with h | h
    · left; rw [h, map_one]
    · right; rw [h, map_one]
  have hi (n : ℕ) :
      (r (normalized u v n), r (normalized u v (n+1))) =
      (transition (r u) (r v))^[n] (1, r u-r v) := by
    induction n with
    | zero => simp [normalized]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih]
      change (_, r (normalized u v (m+2))) = _
      rw [normalized]
      simp only [transition, map_mul, map_sub, map_pow, map_ofNat]
  have he := hi (12*k)
  rw [Function.iterate_mul, Function.iterate_fixed (return_mod_three _ _ hr)] at he
  have hone : r (normalized u v (12*k)) = 1 := congrArg Prod.fst he
  intro hzero
  rw [hzero, map_zero] at hone
  exact zero_ne_one hone

private theorem find_scale (A D : ℚ_[3]) (hD : D ≠ 0) :
    ∃ (L : ℚ_[3]) (u v : ℤ_[3]), L ≠ 0 ∧ (u = 1 ∨ v = 1) ∧
      A = L * u ∧ D = L * v := by
  have scale (x L : ℚ_[3]) (hL : L ≠ 0) (hx : ‖x‖ ≤ ‖L‖) :
      ∃ z : ℤ_[3], x = L * z := by
    have h : ‖x/L‖ ≤ 1 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hL), one_mul]
      exact hx
    refine ⟨⟨x/L, h⟩, ?_⟩
    exact (mul_div_cancel₀ x hL).symm
  rcases le_total ‖A‖ ‖D‖ with h | h
  · obtain ⟨u, hu⟩ := scale A D hD h
    exact ⟨D, u, 1, hD, Or.inr rfl, hu, by simp⟩
  · have hA := norm_pos_iff.mp ((norm_pos_iff.mpr hD).trans_le h)
    obtain ⟨v, hv⟩ := scale D A hA h
    exact ⟨A, 1, v, hA, Or.inl rfl, by simp, hv⟩

/-- Dividing both characteristic parameters by one of maximal norm
makes the normalized recurrence integral and periodic modulo three. -/
theorem recurrence_nonzero_twelve (s : ℕ → ℚ_[3]) (T D : ℚ_[3]) (hD : D ≠ 0)
    (h0 : s 0 ≠ 0) (h1 : s 1 = (T^2-D)*s 0)
    (step : ∀ m, s (m+2) = (T^2-2*D)*s (m+1)-D^2*s m)
    (k : ℕ) : s (12*k) ≠ 0 := by
  obtain ⟨L, u, v, hL, huv, hT, hv⟩ := find_scale (T^2) D hD
  have hs (n : ℕ) : s n = s 0 * L^n * (normalized u v n : ℚ_[3]) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [normalized]
    | one =>
      rw [h1, hT, hv, normalized, PadicInt.coe_sub]
      ring
    | more m hm hm1 =>
      have htwo : ((2 : ℤ_[3]) : ℚ_[3]) = 2 := PadicInt.coe_natCast 2
      rw [step, hm1, hm, hT, hv, normalized]
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, htwo]
      ring
  rw [hs]
  exact mul_ne_zero (mul_ne_zero h0 (pow_ne_zero _ hL))
    (PadicInt.coe_ne_zero.mpr (normalized_nonzero u v huv k))

/-- Specialization to the subsequence at multiples of 24. -/
theorem recurrence_nonzero (s : ℕ → ℚ_[3]) (T D : ℚ_[3]) (hD : D ≠ 0)
    (h0 : s 0 ≠ 0) (h1 : s 1 = (T^2-D)*s 0)
    (step : ∀ m, s (m+2) = (T^2-2*D)*s (m+1)-D^2*s m)
    (k : ℕ) : s (24*k) ≠ 0 := by
  rw [show 24*k = 12*(2*k) by ring]
  exact recurrence_nonzero_twelve s T D hD h0 h1 step (2*k)

#print axioms recurrence_nonzero_twelve
#print axioms recurrence_nonzero

end CompactDualSpectrum.Transport
