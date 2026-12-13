import PrimeTransportCurve

/-!
# P-256 in a finite projective chart

The least nonnegative x and y representatives form two base-p digits.
Their packed value fits below 3^324, so reducing it to this precision
loses neither digit. The identity uses the separate point at infinity.
The transported law is defined on the image of these representatives.
-/

set_option exponentiation.threshold 400

noncomputable section

namespace CompactDualSpectrum.Transport

open CompactDualSpectrum.GridComparison
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- The ring of the selected finite precision. -/
abbrev DigitRing := ZMod (3^324)

local instance : Fact (1 < (3 : ℕ)^324) := ⟨by decide⟩

theorem p256_digits_capacity : pR ^ 2 < 3^324 := by decide

/-- Both coordinates fit without wraparound in the first projective component. -/
theorem p256_digits_bound (x y : ZMod pR) : x.val + pR * y.val < 3^324 := by
  apply lt_trans _ p256_digits_capacity
  calc
    _ < pR + pR * y.val := Nat.add_lt_add_right x.val_lt _
    _ = pR * y.val.succ := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ pR * pR := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt y.val_lt)
    _ = pR ^ 2 := (sq pR).symm

/-- Canonical vectors for the finite-precision chart. -/
def p256Digits : P256.E.Point → Fin 2 → DigitRing
  | .zero => ![1, 0]
  | .some x y _ => ![↑(x.val + pR*y.val), 1]

@[simp] theorem p256Digits_zero : p256Digits 0 = ![1, 0] := rfl

@[simp] theorem p256Digits_some (x y : ZMod pR) (h : P256.E.Nonsingular x y) :
    p256Digits (.some x y h) = ![↑(x.val + pR*y.val), 1] := rfl

/-- Reading the first component recovers exactly the value used in curveCode. -/
theorem p256Digits_read (x y : ZMod pR) (h : P256.E.Nonsingular x y) :
    (p256Digits (.some x y h) 0).val = x.val + pR*y.val :=
  ZMod.val_natCast_of_lt (p256_digits_bound x y)

/-- Each vector represents a projective point over the local ring. -/
theorem p256Digits_primitive (P : P256.E.Point) : ∃ i, p256Digits P i = 1 := by
  cases P
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- The finite canonical representatives recover the full 3-adic code. -/
theorem p256Digits_curveCode (P : P256.E.Point) :
    (if p256Digits P 1 = 0 then none else some ↑(p256Digits P 0).val) =
      curveCode P256.E P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact if_pos (show p256Digits 0 1 = 0 from rfl)
  · rw [if_neg (show p256Digits (.some x y hxy) 1 ≠ 0 from one_ne_zero),
      p256Digits_read, curveCode_some]

/-- Even vanishing of the two-by-two determinant suffices for separation. -/
theorem p256Digits_det (P Q : P256.E.Point)
    (h : p256Digits P 0 * p256Digits Q 1 = p256Digits P 1 * p256Digits Q 0) :
    P = Q := by
  rcases P with _ | ⟨x, y, hxy⟩ <;> rcases Q with _ | ⟨u, v, huv⟩
  · rfl
  · change (1:DigitRing) * 1 = 0 * _ at h
    rw [one_mul, zero_mul] at h
    exact (one_ne_zero h).elim
  · change _ * (0:DigitRing) = 1 * 1 at h
    rw [mul_zero, one_mul] at h
    exact (zero_ne_one h).elim
  · change p256Digits (.some x y hxy) 0 * 1 = 1 * p256Digits (.some u v huv) 0 at h
    rw [mul_one, one_mul] at h
    have hd := congrArg ZMod.val h
    rw [p256Digits_read, p256Digits_read] at hd
    apply curveCode_injective P256.E
    rw [curveCode_some, curveCode_some, hd]

/-- Arbitrary unit changes of representative preserve injectivity. -/
theorem p256Digits_sep (P Q : P256.E.Point)
    (h : ∃ u : DigitRingˣ, p256Digits P = (u : DigitRing) • p256Digits Q) : P = Q := by
  obtain ⟨u, hu⟩ := h
  apply p256Digits_det
  rw [hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
    mul_assoc, mul_comm (p256Digits Q 0)]

theorem p256Digits_injective : Function.Injective p256Digits :=
  fun P Q h => p256Digits_sep P Q ⟨1, by simpa using h⟩

/-- Addition, negation and both scalar actions on the image of the finite chart. -/
theorem p256_digits_law :
    letI := law p256Digits p256Digits_injective
    let e := transportEquiv p256Digits p256Digits_injective
    (∀ P, (e P).val = p256Digits P) ∧ e 0 = 0 ∧
      (∀ P Q, e (P + Q) = e P + e Q) ∧ (∀ P, e (-P) = -e P) ∧
      (∀ (k : ℕ) P, e (k • P) = k • e P) ∧ (∀ (k : ℤ) P, e (k • P) = k • e P) :=
  transported_law p256Digits p256Digits_injective

#print axioms p256_digits_capacity
#print axioms p256Digits_read
#print axioms p256Digits_primitive
#print axioms p256Digits_curveCode
#print axioms p256Digits_det
#print axioms p256Digits_sep
#print axioms p256Digits_injective
#print axioms p256_digits_law

end CompactDualSpectrum.Transport
