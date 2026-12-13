import PrimeOrientedTriple
import PrimeP256NoRoot

/-!
# A rational transition law from the difference of the horizontal branches

The sum gives negation. For the difference, reversing the orientation
negates the output point, so its abscissa descends to a rational function.
The two poles are always excluded from the affine formula.
-/

namespace CompactDualSpectrum

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-- Abscissa of Q−R when P, Q and R are the three horizontal intersections. -/
def chordDiffX (b x : K) : K := (x^3 + 4*b) / (3*(4-x^2))

theorem chordDiffX_equation {x : K} (b : K) (hx : 3*(4-x^2) ≠ 0) :
    (3*(4-x^2)) * (cubicTrace (chordDiffX b x) + b) =
    (2*chordDiffX b x + x)^2 * (cubicTrace x + b) := by
  have h : chordDiffX b x * (3*(4-x^2)) = x^3 + 4*b := div_mul_cancel₀ _ hx
  unfold cubicTrace
  linear_combination ((chordDiffX b x)^2 + x*chordDiffX b x + x^2 - 3) * h

/-- The joint double cover W² = (x²−4) f(x) maps back to the short cubic.
The scalar d allows the same formula on the two twists. -/
theorem joint_to_short {b x W d δ : K} (hx : 3*(4-x^2) ≠ 0)
    (hδ : δ^2 = -3) (h : d*W^2 = (x^2-4)*(cubicTrace x + b)) :
    d*((2*chordDiffX b x + x)*δ*W/(3*(4-x^2)))^2 = cubicTrace (chordDiffX b x) + b := by
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hx), mul_pow,
    mul_left_comm, h, mul_pow, hδ]
  linear_combination -(3*(4-x^2)) * chordDiffX_equation b hx

theorem ChordLift.difference [DecidableEq K] {b : K}
    (hΔ : (minusThreeCurve b).Δ ≠ 0) (L : ChordLift b) (hx : 3*(4-L.x^2) ≠ 0) :
    minusThreeX (L.rotate.point hΔ - L.rotate.rotate.point hΔ) =
      some (chordDiffX b L.x) := by
  have hs : (L.u - (-L.x-L.u))^2 = 3*(4-L.x^2) := by
    rw [← L.orientation]
    ring
  have hne : L.u ≠ -L.x-L.u := by
    intro e
    exact hx (by rw [← hs, ← e, sub_self, zero_pow (by decide : 2 ≠ 0)])
  have hh : L.rotate.x ≠ L.rotate.rotate.x := hne
  rw [sub_eq_add_neg, ChordLift.point, ChordLift.point, Point.neg_some,
    Point.add_some (fun h => hh h.1), minusThreeX, Option.some.injEq,
    addX, slope_of_X_ne hh, negY]
  simp only [minusThreeCurve, ChordLift.rotate, zero_mul, sub_zero, add_zero, sub_neg_eq_add]
  rw [div_pow, hs, chordDiffX]
  rw [eq_div_iff hx, sub_mul, sub_mul, div_mul_cancel₀ _ hx]
  have hb := L.base
  unfold cubicTrace at hb
  linear_combination 4 * hb

namespace GridComparison.P256

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- +1 for E, −1 for its quadratic twist in the common x chart. -/
noncomputable def side (x : F) : ℤ := quadraticChar F (cubicTrace x + (bR : F))

noncomputable def splitSign (x : F) : ℤ := quadraticChar F (x^2-4)

def transition (x : F) := chordDiffX (bR : F) x

theorem side_sign (x : F) : side x = 1 ∨ side x = -1 :=
  quadraticChar_dichotomy (no_cubic_root x)

theorem on_short (x : F) :
    side x = 1 ↔ IsSquare (cubicTrace x + (bR : F)) :=
  quadraticChar_one_iff_isSquare (no_cubic_root x)

theorem minus_one_char : quadraticChar F (-1) = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  have h : jacobiSym (-1) pR = -1 := by unfold pR; norm_num
  simpa only [Int.cast_neg, Int.cast_one] using ZMod.nonsquare_of_jacobiSym_eq_neg_one h

theorem on_twist (x : F) :
    side x = -1 ↔ IsSquare (-(cubicTrace x + (bR : F))) := by
  rw [← quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (no_cubic_root x)),
    ← neg_one_mul (cubicTrace x + (bR : F)), map_mul, minus_one_char, neg_one_mul, neg_eq_iff_eq_neg]
  rfl

theorem residual_sign (x : F) :
    quadraticChar F (3*(4-x^2)) = splitSign x := by
  let s : F := 45744877285958223450796630095457684382671442873234671750989327271376991331938
  have hs : s^2 = -3 := by unfold s; decide +kernel
  have hs0 : s ≠ 0 := by unfold s; decide +kernel
  rw [show 3*(4-x^2) = s^2*(x^2-4) by rw [hs]; ring,
    map_mul, quadraticChar_sq_one' hs0, one_mul]
  rfl

private theorem branch_ne {x : F} (hx : x^2 ≠ 4) : 3*(4-x^2) ≠ 0 :=
  mul_ne_zero (by decide +kernel) (sub_ne_zero.mpr (Ne.symm hx))

/-- The extra square factor cannot vanish. The argument uses the independent
cubic nonvanishing certificate, without using a point count. -/
theorem transition_factor_ne {x : F} (hx : x^2 ≠ 4) : 2*transition x + x ≠ 0 := by
  intro h
  have he := chordDiffX_equation (bR : F) (branch_ne hx)
  change 2*chordDiffX (bR : F) x + x = 0 at h
  rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
  exact mul_ne_zero (branch_ne hx) (no_cubic_root _) he

/-- Split reciprocal coordinates stay on their side, nonsplit coordinates
cross to the other side. This holds on the entire pole-free base field. -/
theorem transition_law {x : F} (hx : x^2 ≠ 4) :
    side (transition x) = splitSign x * side x := by
  have h := congrArg (quadraticChar F) (chordDiffX_equation (bR : F) (branch_ne hx))
  have hf := transition_factor_ne hx
  unfold transition at hf
  rw [map_mul, residual_sign, map_mul, quadraticChar_sq_one' hf, one_mul] at h
  have h2 : splitSign x ^ 2 = 1 := quadraticChar_sq_one (sub_ne_zero.mpr hx)
  change splitSign x * side (transition x) = side x at h
  rw [← h, ← mul_assoc, ← sq, h2, one_mul]

/-- Recursion tracks both signs and stops before either pole. -/
theorem transition_iterate (x : F) (n : ℕ)
    (hok : ∀ i < n, (transition^[i] x)^2 ≠ 4) :
    side (transition^[n] x) =
      (∏ i ∈ Finset.range n, splitSign (transition^[i] x)) * side x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', transition_law (hok n (by omega)),
      ih (fun i hi => hok i (by omega)), Finset.prod_range_succ]
    ring

end GridComparison.P256
end CompactDualSpectrum

#print axioms CompactDualSpectrum.ChordLift.difference
#print axioms CompactDualSpectrum.joint_to_short
#print axioms CompactDualSpectrum.GridComparison.P256.on_twist
#print axioms CompactDualSpectrum.GridComparison.P256.transition_law
#print axioms CompactDualSpectrum.GridComparison.P256.transition_iterate
