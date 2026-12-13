import PrimeTransportOrder
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Prod

/-!
# Small complex spectra cannot support the squaring action

Multiplication by a common nonzero factor cancels from ratios. Iterating
the map z ↦ r z² therefore squares ratios. If x/y is a nontrivial nR-th
root of unity, the primality certificate makes its order exactly nR.
All the powers with exponents 1, 2, 4, ... below nR must be distinct,
yet each arises from an ordered pair in the original spectrum.
-/

namespace CompactDualSpectrum.Plane

open CompactDualSpectrum.GridComparison

/-- A lower bound on the number of ordered pairs in a stable spectrum. -/
theorem spectrum_size_bound (s : Finset ℂ) (r : ℂ) (hr : r ≠ 0)
    (stable : ∀ z ∈ s, r*z^2 ∈ s) (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s)
    (hy0 : y ≠ 0) (hxy : x ≠ y) (hroot : (x/y)^nR = 1)
    (k : ℕ) (hk : 2^k ≤ nR) : k ≤ s.card * s.card := by
  letI : Fact nR.Prime := ⟨Transport.order_prime⟩
  have ho : orderOf (x/y) = nR :=
    orderOf_eq_prime hroot (fun h => hxy ((div_eq_one_iff_eq hy0).mp h))
  let F : s → s := fun z => ⟨r*z.val^2, stable z.val z.property⟩
  let P : ℕ → s × s := fun i => (F^[i] ⟨x, hx⟩, F^[i] ⟨y, hy⟩)
  have ratio (i : ℕ) : (P i).1.val / (P i).2.val = (x/y)^(2^i) := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      unfold P
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (r * (P i).1.val^2) / (r * (P i).2.val^2) = _
      rw [mul_div_mul_left _ _ hr, ← div_pow, ih, pow_succ (2:ℕ) i, pow_mul]
  have lt (i : Fin k) : 2^i.val ∈ Set.Iio (orderOf (x/y)) := by
    rw [Set.mem_Iio, ho]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) i.isLt) hk
  have inj : Function.Injective (fun i : Fin k => P i.val) := by
    intro i j he
    have hp : (x/y)^(2^i.val) = (x/y)^(2^j.val) := by
      rw [← ratio, ← ratio, show P i.val = P j.val from he]
    exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2)
      (pow_injOn_Iio_orderOf (lt i) (lt j) hp))
  have h := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using h

/-- The same argument at 255 iterates forces at least 16 distinct eigenvalues. -/
theorem spectrum_card_ge_sixteen (s : Finset ℂ) (r : ℂ) (hr : r ≠ 0)
    (stable : ∀ z ∈ s, r*z^2 ∈ s) (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s)
    (hy0 : y ≠ 0) (hxy : x ≠ y) (hroot : (x/y)^nR = 1) : 16 ≤ s.card := by
  have h := spectrum_size_bound s r hr stable x y hx hy hy0 hxy hroot 255 (by decide)
  by_contra! hsmall
  have hs : s.card ≤ 15 := Nat.le_of_lt_succ hsmall
  exact (by decide : ¬ 255 ≤ 15 * 15) (h.trans (Nat.mul_le_mul hs hs))

/-- Three complex eigenvalues give at most nine possible ordered pairs. -/
theorem spectrum_not_stable (s : Finset ℂ) (hs : s.card ≤ 3) (r : ℂ) (hr : r ≠ 0)
    (stable : ∀ z ∈ s, r*z^2 ∈ s) (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s)
    (hy0 : y ≠ 0) (hxy : x ≠ y) (hroot : (x/y)^nR = 1) : False := by
  have h := spectrum_size_bound s r hr stable x y hx hy hy0 hxy hroot 10 (by decide)
  exact (by decide : ¬ 10 ≤ 3 * 3) (h.trans (Nat.mul_le_mul hs hs))

/-- Set version for a finite spectrum given by a membership predicate. -/
theorem spectrum_not_stable_set (s : Set ℂ) (hf : s.Finite) (hs : s.ncard ≤ 3)
    (r : ℂ) (hr : r ≠ 0) (stable : ∀ z ∈ s, r*z^2 ∈ s)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (hroot : (x/y)^nR = 1) : False := by
  rw [Set.ncard_eq_toFinset_card s hf] at hs
  exact spectrum_not_stable hf.toFinset hs r hr
    (fun z hz => hf.mem_toFinset.mpr (stable z (hf.mem_toFinset.mp hz)))
    x y (hf.mem_toFinset.mpr hx) (hf.mem_toFinset.mpr hy) hy0 hxy hroot

#print axioms spectrum_size_bound
#print axioms spectrum_card_ge_sixteen
#print axioms spectrum_not_stable
#print axioms spectrum_not_stable_set

end CompactDualSpectrum.Plane
