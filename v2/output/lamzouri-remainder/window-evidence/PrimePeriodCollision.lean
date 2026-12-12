import PrimeReducedCollision

/-!
# A collision among smaller exponents

Reflect the square of index pairs in its centre. Each pair of reflected
values has product n^B. At least half have square at most n^B. Applying
the pigeonhole principle only to these values reduces the exponent in
the upper bound and allows the labels to come from any period action.
-/

namespace CompactDualSpectrum

theorem period_collision {n p q d : ℕ} [NeZero d] (hp : p.Prime) (hnq : n = p * q)
    (hq : 0 < q) (hpow : ¬ ∃ k : ℕ, n = p ^ k) (f : ℕ → ℕ → ZMod d) :
    ∃ u v : ℕ, u < v ∧ v ^ 2 ≤ n ^ (2 * d).sqrt ∧
      ∃ i j a b : ℕ, u = q ^ i * p ^ j ∧ v = q ^ a * p ^ b ∧ f i j = f a b := by
  classical
  let B := (2 * d).sqrt
  let I := Fin (B + 1)
  let value (x : I × I) := q ^ x.1.val * p ^ x.2.val
  let reflect (x : I × I) := (x.1.rev, x.2.rev)
  let S := Finset.univ.filter (fun x : I × I => value x ^ 2 ≤ n ^ B)
  have hprod (x : I × I) : value x * value (reflect x) = n ^ B := by
    have hsum (i : I) : i.val + i.rev.val = B := by
      rw [Fin.val_rev]
      have : i.val < B + 1 := i.isLt
      omega
    unfold value reflect
    dsimp only
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, hsum, hsum, ← mul_pow, mul_comm q p, ← hnq]
  have hcover : Finset.univ ⊆ S ∪ S.image reflect := by
    intro x _
    rw [Finset.mem_union]
    rcases le_total (value x) (value (reflect x)) with h | h
    · left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rw [sq, ← hprod x]; exact Nat.mul_le_mul_left _ h⟩
    · right
      refine Finset.mem_image.mpr ⟨reflect x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [sq, ← hprod x]
        exact Nat.mul_le_mul_right _ h
      · simp only [reflect, Fin.rev_rev, Prod.mk.eta]
  have hsize : 2 * d < S.card + S.card := by
    calc
      2 * d < (Finset.univ : Finset (I × I)).card := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        exact Nat.lt_succ_sqrt (2 * d)
      _ ≤ (S ∪ S.image reflect).card := Finset.card_le_card hcover
      _ ≤ S.card + (S.image reflect).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
  have hcard : Fintype.card (ZMod d) < Fintype.card S := by
    rw [ZMod.card, Fintype.card_coe]
    omega
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : S => f x.val.1.val x.val.2.val) hcard
  have hv : value x.val ≠ value y.val := by
    intro h
    obtain ⟨h₁, h₂⟩ := reduced_pair_injective hp hq hnq hpow h
    exact hne (Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂)))
  have hb (x : S) : value x.val ^ 2 ≤ n ^ B := (Finset.mem_filter.mp x.property).2
  rcases lt_or_gt_of_ne hv with h | h
  · exact ⟨_, _, h, hb y, _, _, _, _, rfl, rfl, he⟩
  · exact ⟨_, _, h, hb x, _, _, _, _, rfl, rfl, he.symm⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.period_collision
