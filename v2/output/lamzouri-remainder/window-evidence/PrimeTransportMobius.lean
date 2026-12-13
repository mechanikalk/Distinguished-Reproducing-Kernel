import PrimeTransportAdic
import Mathlib.Tactic.FieldSimp

/-!
# Periodic points of projective transformations over ℚ₃ with a fixed point

For a periodic point x distinct from 0, the two corresponding vectors
form a basis. Taking their lines to 0 and infinity respectively puts
the transformation into affine form on the orbit of x. The argument
uses only the specified points and allows arbitrary nonzero rescalings.
-/

namespace CompactDualSpectrum.Transport

/-- A fixed point and a periodic point on a projectively separated subset
of the 3-adic line force the latter point to have period dividing two. -/
theorem mobius_period_two {A : Type*} [Zero A] (f : A → A) (h0 : f 0 = 0)
    (X Y : A → ℚ_[3]) (sep : ∀ x y, X x * Y y = Y x * X y → x = y)
    (a b c d : ℚ_[3])
    (step : ∀ x, ∃ t : ℚ_[3], t ≠ 0 ∧ X (f x) = t*(a*X x + b*Y x) ∧
      Y (f x) = t*(c*X x+d*Y x))
    (x : A) {n : ℕ} (hn : 0 < n) (hx : f^[n] x = x) : f (f x) = x := by
  by_cases hx0 : x = 0
  · rw [hx0, h0, h0]
  -- D is the determinant of representatives. M applies the matrix to its first input.
  let D := fun z w => X z * Y w - Y z * X w
  let M := fun z w => (a*X z + b*Y z) * Y w - (c*X z + d*Y z) * X w
  have hD : D x 0 ≠ 0 := fun he => hx0 (sep x 0 (sub_eq_zero.mp he))
  have hM (z w : A) : M z w = 0 ↔ f z = w := by
    obtain ⟨t, ht, hX, hY⟩ := step z
    have he : D (f z) w = t * M z w := by
      unfold D M
      rw [hX, hY]
      ring
    rw [← mul_eq_zero_iff_left ht, ← he]
    exact ⟨fun h => sep _ _ (sub_eq_zero.mp h), fun h => by rw [h]; unfold D; ring⟩
  have hm0 : M 0 0 = 0 := (hM 0 0).mpr h0
  have hm : M x 0 ≠ 0 := by
    intro he
    have hf := (hM x 0).mp he
    apply hx0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply, hf, Function.iterate_fixed h0] at hx
    exact hx.symm
  -- Use the affine ratio only off the fixed line. At x this ratio vanishes.
  let r := fun z => D z x / D z 0
  let u := -M 0 x / M x 0
  let v := M x x / M x 0
  have advance (z : A) (hz : D z 0 ≠ 0) :
      D (f z) 0 ≠ 0 ∧ r (f z) = u * r z + v := by
    obtain ⟨t, ht, hX, hY⟩ := step z
    have expand (w : A) : D x 0 * D (f z) w =
        t * (-M 0 w * D z x + M x w * D z 0) := by
      unfold D M
      rw [hX, hY]
      ring
    have hV := expand 0
    rw [hm0, neg_zero, zero_mul, zero_add] at hV
    have hnz : D (f z) 0 ≠ 0 := by
      intro he
      rw [he, mul_zero] at hV
      exact (mul_ne_zero ht (mul_ne_zero hm hz)) hV.symm
    refine ⟨hnz, ?_⟩
    unfold r u v
    rw [← mul_div_mul_left (D (f z) x) (D (f z) 0) hD, expand x, hV]
    field_simp
  have iter (k : ℕ) : D (f^[k] x) 0 ≠ 0 ∧
      r (f^[k] x) = (fun y : ℚ_[3] => u*y+v)^[k] (r x) := by
    induction k with
    | zero => exact ⟨hD, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨(advance _ ih.1).1, by rw [(advance _ ih.1).2, ih.2]⟩
  have hn' := (iter n).2
  rw [hx] at hn'
  have htwo := affine_period_two u v (r x) hn hn'.symm
  have hr : r (f (f x)) = 0 := by
    calc
      _ = (fun y : ℚ_[3] => u*y+v)^[2] (r x) := (iter 2).2
      _ = r x := htwo
      _ = 0 := by unfold r D; rw [mul_comm (Y x), sub_self, zero_div]
  apply sep
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right (iter 2).1)

#print axioms mobius_period_two

end CompactDualSpectrum.Transport
