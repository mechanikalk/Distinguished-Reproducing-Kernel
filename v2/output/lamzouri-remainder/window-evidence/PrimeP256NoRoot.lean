import PrimeEndomorphismP256

/-!
# The third-index response excludes roots of the P-256 cubic

The proof uses the field-prime certificate, the two offset signs and the
third-index evaluation of b. It does not require the elliptic group order.
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- If both offsets of a cubic output are nonsquares then both offsets of
its input are nonsquares. This gives a reciprocal lift in the prime field
and forces the output to return at the third index. -/
theorem cubic_image_third_return {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hd : 3 ∣ p - 1)
    {y : ZMod p} (hm : ¬ IsSquare (cubicTrace y - 2))
    (ha : ¬ IsSquare (cubicTrace y + 2)) :
    traceFast (cubicTrace y) ((p - 1) / 3) = 2 := by
  have hl : ¬ IsSquare (y - 2) := by
    intro h
    apply hm
    rw [show cubicTrace y - 2 = (y - 2) * (y + 1)^2 by unfold cubicTrace; ring]
    exact h.mul (IsSquare.sq _)
  have hr : ¬ IsSquare (y + 2) := by
    intro h
    apply ha
    rw [show cubicTrace y + 2 = (y + 2) * (y - 1)^2 by unfold cubicTrace; ring]
    exact h.mul (IsSquare.sq _)
  obtain ⟨z, hz, rfl, _⟩ := trace_negative_pair hp hl hr
  rw [cubicTrace_pair hz, traceFast_pair (pow_ne_zero _ hz), ← pow_mul,
    Nat.mul_div_cancel' hd, ZMod.pow_card_sub_one_eq_one hz]
  simp [gaussianPair, one_add_one_eq_two]

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- The value −1 at the third index of b precludes b = D₃(−x). -/
theorem no_cubic_root (x : F) : cubicTrace x + (bR : F) ≠ 0 := by
  intro h
  have he : cubicTrace (-x) = (bR : F) := by
    unfold cubicTrace at *
    linear_combination -h
  have hm : ¬ IsSquare (cubicTrace (-x) - 2) := by
    rw [he]
    simpa only [Int.cast_sub, Int.cast_ofNat] using
      ZMod.nonsquare_of_jacobiSym_eq_neg_one p256_critical_symbols.1
  have ha : ¬ IsSquare (cubicTrace (-x) + 2) := by
    rw [he]
    simpa only [Int.cast_add, Int.cast_ofNat] using
      ZMod.nonsquare_of_jacobiSym_eq_neg_one p256_critical_symbols.2
  have hr := cubic_image_third_return (by decide +kernel) (by decide +kernel) hm ha
  rw [he, p256_third_contrast.2] at hr
  exact (by decide +kernel : (-1 : F) ≠ 2) hr

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.cubic_image_third_return
#print axioms CompactDualSpectrum.GridComparison.P256.no_cubic_root
