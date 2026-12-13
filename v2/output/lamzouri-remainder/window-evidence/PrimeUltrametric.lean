import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Translation-invariant ultrametrics on groups of prime order

A ball about zero is an additive subgroup. The proof does not require
that the distance separates points. Thus it also applies to distances
pulled back along an arbitrary map, provided translation invariance holds.
-/

namespace CompactDualSpectrum.PrimeDistance

variable {A R : Type*} [AddCommGroup A] [LinearOrder R]
  (d : A → A → R)
  (sym : ∀ x y, d x y = d y x)
  (shift : ∀ x y z, d (x + z) (y + z) = d x y)
  (ultra : ∀ x y z, d x z ≤ max (d x y) (d y z))

include sym shift ultra

/-- Every nonzero displacement attains the largest distance from zero. -/
theorem origin_bound (hp : (Nat.card A).Prime) {x : A} (hx : x ≠ 0) (y : A) :
    d 0 y ≤ d 0 x := by
  letI : Fact (Nat.card A).Prime := ⟨hp⟩
  let B : AddSubgroup A := {
    carrier := {z | d 0 z ≤ d 0 x}
    zero_mem' := by
      change d 0 0 ≤ d 0 x
      exact (ultra 0 x 0).trans (max_le le_rfl (sym x 0).le)
    add_mem' := by
      intro a b ha hb
      have h : d a (a + b) = d 0 b := by
        simpa only [zero_add, add_comm b a] using shift 0 b a
      exact (ultra 0 a (a + b)).trans (max_le ha (h.le.trans hb))
    neg_mem' := by
      intro a ha
      have h : d 0 (-a) = d 0 a := by
        simpa only [add_neg_cancel, zero_add, sym a 0] using (shift a 0 (-a))
      exact h.le.trans ha
  }
  have hn : x ∈ B := show d 0 x ≤ d 0 x from le_rfl
  have ht : B = ⊤ := B.eq_bot_or_eq_top_of_prime_card.resolve_left (by
    intro h
    rw [h, AddSubgroup.mem_bot] at hn
    exact hx hn)
  change y ∈ B
  rw [ht]
  exact AddSubgroup.mem_top y

/-- Every pair of distinct points has the same distance. -/
theorem constant_off_diagonal (hp : (Nat.card A).Prime) {a b u v : A}
    (hab : a ≠ b) (huv : u ≠ v) : d a b = d u v := by
  have he (x y : A) : d x y = d 0 (y-x) := by
    simpa only [add_neg_cancel, sub_eq_add_neg] using (shift x y (-x)).symm
  rw [he a b, he u v]
  exact le_antisymm
    (origin_bound d sym shift ultra hp (sub_ne_zero.mpr huv.symm) _)
    (origin_bound d sym shift ultra hp (sub_ne_zero.mpr hab.symm) _)

end CompactDualSpectrum.PrimeDistance

#print axioms CompactDualSpectrum.PrimeDistance.constant_off_diagonal

