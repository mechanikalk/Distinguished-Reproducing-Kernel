import PrimeTransportMobius
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Finite sets in the 3-adic projective line

A singular matrix can only give a constant map on a projectively separated
set. Otherwise the induced map is injective. On a finite set every point
is then periodic, so the fixed-point hypothesis forces the square to act
as the identity.
-/

namespace CompactDualSpectrum.Transport

/-- The determinant controls collisions even when the scaling varies by point. -/
theorem mobius_collision {A : Type*} (f : A → A)
    (X Y : A → ℚ_[3]) (sep : ∀ x y, X x * Y y = Y x * X y → x = y)
    (a b c d : ℚ_[3])
    (step : ∀ x, ∃ t : ℚ_[3], t ≠ 0 ∧ X (f x) = t*(a*X x + b*Y x) ∧
      Y (f x) = t*(c*X x+d*Y x))
    (x y : A) : f x = f y ↔ a*d - b*c = 0 ∨ x = y := by
  let D := fun z w => X z * Y w - Y z * X w
  have det (z w : A) : D z w = 0 ↔ z = w := by
    exact ⟨fun h => sep _ _ (sub_eq_zero.mp h), fun h => by rw [h]; unfold D; ring⟩
  obtain ⟨s, hs, hXs, hYs⟩ := step x
  obtain ⟨t, ht, hXt, hYt⟩ := step y
  have h : D (f x) (f y) = (s*t) * ((a*d-b*c) * D x y) := by
    unfold D
    rw [hXs, hYs, hXt, hYt]
    ring
  rw [← det (f x) (f y), h, mul_eq_zero_iff_left (mul_ne_zero hs ht), mul_eq_zero, det]

/-- A nonsingular projective map fixing 0 on a finite set squares to the identity. -/
theorem mobius_square {A : Type*} [Zero A] [Finite A] (f : A → A) (h0 : f 0 = 0)
    (X Y : A → ℚ_[3]) (sep : ∀ x y, X x * Y y = Y x * X y → x = y)
    (a b c d : ℚ_[3]) (hd : a*d - b*c ≠ 0)
    (step : ∀ x, ∃ t : ℚ_[3], t ≠ 0 ∧ X (f x) = t*(a*X x + b*Y x) ∧
      Y (f x) = t*(c*X x+d*Y x))
    (x : A) : f (f x) = x := by
  have hinj : Function.Injective f :=
    fun y z h => ((mobius_collision f X Y sep a b c d step y z).mp h).resolve_left hd
  obtain ⟨n, hn, hx⟩ := Function.mem_periodicPts.mp (hinj.mem_periodicPts x)
  exact mobius_period_two f h0 X Y sep a b c d step x hn hx

/-- A single nonzero image, together with f 0 = 0, guarantees nonsingularity. -/
theorem mobius_square_of_nonconstant {A : Type*} [Zero A] [Finite A]
    (f : A → A) (h0 : f 0 = 0)
    (X Y : A → ℚ_[3]) (sep : ∀ x y, X x * Y y = Y x * X y → x = y)
    (a b c d : ℚ_[3]) (hne : ∃ x, f x ≠ 0)
    (step : ∀ x, ∃ t : ℚ_[3], t ≠ 0 ∧ X (f x) = t*(a*X x + b*Y x) ∧
      Y (f x) = t*(c*X x+d*Y x))
    (x : A) : f (f x) = x := by
  obtain ⟨y, hy⟩ := hne
  have hd : a*d - b*c ≠ 0 := by
    intro h
    exact hy (((mobius_collision f X Y sep a b c d step y 0).mpr (Or.inl h)).trans h0)
  exact mobius_square f h0 X Y sep a b c d hd step x

#print axioms mobius_collision
#print axioms mobius_square
#print axioms mobius_square_of_nonconstant

end CompactDualSpectrum.Transport
