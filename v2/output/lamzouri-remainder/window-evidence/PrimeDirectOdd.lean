import PrimeDirectProjection
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Order.Ring.Abs

/-!
# An odd rational conic chart allows only involutive permutations fixing zero

Projection away from the origin gives a fractional linear law on nonzero
parameters. Comparing opposite parameters forces a reciprocal law or a
scaling law. The reciprocal law squares to the identity. A rational scaling
with a finite nonzero orbit has multiplier of square one.
-/

namespace CompactDualSpectrum.Direct

open CompactDualSpectrum.Plane

private theorem rational_scaling {A : Type*} [Finite A] (f : A → A)
    (hf : Function.Injective f) (u : A → ℚ) (hu : Function.Injective u)
    (r : ℚ) (hs : ∀ y, u (f y) = r * u y) (x : A) (hx : u x ≠ 0) :
    f (f x) = x := by
  obtain ⟨n, hn, he⟩ := hf.mem_periodicPts x
  change f^[n] x = x at he
  have hpow (k : ℕ) : u (f^[k] x) = r ^ k * u x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hs, ih, pow_succ', mul_assoc]
  have hroot : r ^ n = 1 := by
    apply mul_right_cancel₀ hx
    rw [← hpow, he, one_mul]
  have hsq : r ^ 2 = 1 := by
    rcases (pow_eq_one_iff_of_ne_zero hn.ne').mp hroot with h | ⟨h, _⟩ <;> simp [h]
  apply hu
  rw [hs, hs, ← mul_assoc, ← sq, hsq, one_mul]

theorem odd_square {A : Type*} [AddCommGroup A] [Finite A]
    (f : A → A) (hf : Function.Injective f) (hf0 : f 0 = 0)
    (hfneg : ∀ x, f (-x) = -f x) (u : A → ℚ) (hu : Function.Injective u)
    (hu0 : u 0 = 0) (hun : ∀ x, u (-x) = -u x)
    (M : Module.End ℂ (Fin 3 → ℂ))
    (step : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ M (conicVec (u x)) = t • conicVec (u (f x)))
    (x : A) : f (f x) = x := by
  by_cases hx : x = 0
  · rw [hx, hf0, hf0]
  have hfx : f x ≠ 0 := fun e => hx (hf (e.trans hf0.symm))
  let z : A → ℂ := fun y => u y
  have hi : Function.Injective z := Rat.cast_injective.comp hu
  have hz : z 0 = 0 := by simp [z, hu0]
  have ho (y : A) : z (-y) = -z y := by simp [z, hun]
  obtain ⟨a, b, c, d, h⟩ := projected f hf hf0 z hi M step
  have law (y : A) (hy : y ≠ 0) :
      c = b * z y * z (f y) ∧ d * z y = a * z (f y) := by
    obtain ⟨_, _, ht, hp⟩ := h y hy
    obtain ⟨_, _, hv, hm⟩ := h (-y) (neg_ne_zero.mpr hy)
    rw [← ht] at hp
    rw [← hv, hfneg, ho, ho] at hm
    constructor
    · linear_combination (hp + hm) / 2
    · linear_combination (hp - hm) / 2
  by_cases ha : a = 0
  · obtain ⟨_, ht, he, _⟩ := h x hx
    rw [ha, zero_add] at he
    have hb : b ≠ 0 := left_ne_zero_of_mul (he.symm ▸ ht : b * z x ≠ 0)
    have hne : z (f x) ≠ 0 := fun e => hfx (hi (e.trans hz.symm))
    have heq := (law (f x) hfx).1.symm.trans (law x hx).1
    rw [mul_right_comm b (z x)] at heq
    exact hi (mul_left_cancel₀ (mul_ne_zero hb hne) heq)
  · have hux : u x ≠ 0 := fun e => hx (hu (e.trans hu0.symm))
    refine rational_scaling f hf u hu (u (f x) / u x) ?_ x hux
    intro y
    by_cases hy : y = 0
    · simp [hy, hf0, hu0]
    rw [div_mul_eq_mul_div, eq_div_iff hux]
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_mul, Rat.cast_mul]
    change z (f y) * z x = z (f x) * z y
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, ← (law y hy).2, ← mul_assoc a, ← (law x hx).2, mul_right_comm]

#print axioms odd_square

end CompactDualSpectrum.Direct
