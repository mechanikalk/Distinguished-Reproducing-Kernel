import PrimeTwistTransition

/-!
# Consequences and explicit witnesses of the twist transition law

We check all four sign combinations, independent of the group orders.
An affine pole is never evaluated in a statement about the rational map.
-/

namespace CompactDualSpectrum.GridComparison.P256

open WeierstrassCurve.Affine

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

theorem transition_fixed_iff {x : F} (hx : x^2 ≠ 4) :
    transition x = x ↔ cubicTrace x + (bR : F) = 0 := by
  have h : 3*(4-x^2) ≠ 0 := mul_ne_zero (by decide +kernel) (sub_ne_zero.mpr (Ne.symm hx))
  rw [transition, chordDiffX, div_eq_iff h]
  have he : x^3 + 4*(bR : F) - x*(3*(4-x^2)) = 4*(cubicTrace x + (bR : F)) := by
    unfold cubicTrace
    ring
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right (by decide +kernel : (4 : F) ≠ 0)]

theorem transition_no_fixed {x : F} (hx : x^2 ≠ 4) : transition x ≠ x :=
  mt (transition_fixed_iff hx).mp (no_cubic_root x)

/-- A closed orbit avoiding the poles has a positive product of split signs. -/
theorem return_sign {x : F} {n : ℕ} (h : transition^[n] x = x)
    (hok : ∀ i < n, (transition^[i] x)^2 ≠ 4) :
    (∏ i ∈ Finset.range n, splitSign (transition^[i] x)) = 1 := by
  have he := transition_iterate x n hok
  rw [h] at he
  rcases side_sign x with hs | hs <;> rw [hs] at he <;> simpa using he.symm

private theorem split_negative {x : F} {t : ℤ} (h : jacobiSym t pR = -1)
    (he : x^2-4 = (t : F)) : splitSign x = -1 := by
  rw [splitSign, he]
  exact quadraticChar_neg_one_iff_not_isSquare.mpr (ZMod.nonsquare_of_jacobiSym_eq_neg_one h)

theorem four_transitions :
    (side 6 = 1 ∧ side (transition 6) = 1) ∧
    (side 8 = 1 ∧ side (transition 8) = -1) ∧
    (side 3 = -1 ∧ side (transition 3) = -1) ∧
    (side 488 = -1 ∧ side (transition 488) = 1) := by
  have s6 : side 6 = 1 := (on_short 6).mpr
    ⟨24739918328848417526480033809572464882617473122143770809273908485596236620747,
      by decide +kernel⟩
  have s8 : side 8 = 1 := (on_short 8).mpr
    ⟨33007957025613346356085470575123756054170604763237140823679624086233114721868,
      by decide +kernel⟩
  have s3 : side 3 = -1 := (on_twist 3).mpr
    ⟨15133027932547114756475385618860988505069845800735271518388628464268575912267,
      by decide +kernel⟩
  have s488 : side 488 = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr missing_488
  have h6 : splitSign 6 = 1 := by
    rw [← residual_sign, show 3*(4-(6 : F)^2) =
      (51893115894234440895355824461154550011018012370932492343076468491763671856307 : F)^2
      by decide +kernel, quadraticChar_sq_one' (by decide +kernel)]
  have h3 : splitSign 3 = 1 := by
    rw [← residual_sign, show 3*(4-(3 : F)^2) =
      (16720649399993842127114053621260551483148862013462621885078218214895217443391 : F)^2
      by decide +kernel, quadraticChar_sq_one' (by decide +kernel)]
  have h8 : splitSign 8 = -1 :=
    split_negative (t := 60) (by unfold pR; norm_num) (by decide +kernel)
  have h488 : splitSign 488 = -1 :=
    split_negative (t := 238140) (by unfold pR; norm_num) (by decide +kernel)
  refine ⟨⟨s6, ?_⟩, ⟨s8, ?_⟩, ⟨s3, ?_⟩, ⟨s488, ?_⟩⟩
  all_goals
    rw [transition_law (by decide +kernel)]
    simp [s6, s8, s3, s488, h6, h8, h3, h488]

/-- Even an arbitrary point map to E fails the prescribed abscissa at 8. -/
theorem no_transition_self_map :
    ¬ ∃ φ : E.Point → E.Point, ∀ x y : F, ∀ h : E.Nonsingular x y, x^2 ≠ 4 →
      minusThreeX (φ (.some x y h)) = some (transition x) := by
  rintro ⟨φ, hφ⟩
  have hi := hφ 8 _ point_eight (by decide +kernel)
  generalize φ _ = Q at hi
  cases Q with
  | zero => simp [minusThreeX] at hi
  | some u v hv =>
    have hu : u = transition 8 := Option.some.inj hi
    have he := (equation_iff ..).mp hv.1
    simp only [E, minusThreeCurve, zero_mul, add_zero, neg_mul, hu] at he
    apply quadraticChar_neg_one_iff_not_isSquare.mp four_transitions.2.1.2
    exact ⟨v, by rw [← sq, he, cubicTrace, sub_eq_add_neg]⟩

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.transition_no_fixed
#print axioms CompactDualSpectrum.GridComparison.P256.return_sign
#print axioms CompactDualSpectrum.GridComparison.P256.four_transitions
#print axioms CompactDualSpectrum.GridComparison.P256.no_transition_self_map
