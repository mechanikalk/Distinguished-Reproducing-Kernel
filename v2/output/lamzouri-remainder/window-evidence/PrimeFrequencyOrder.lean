import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

/-!
The frequency recursion sends `w` to `w ^ n` starting at a primitive
`r`th root. Coprimality makes the recursion periodic from the first term,
with exact period equal to the multiplicative order of `n` modulo `r`.
-/

namespace CompactDualSpectrum

/-- The finite divisibility checks are equivalent to a lower bound on the order. -/
theorem frequency_order_iff {n r D : ℕ} (hn : 1 < n) (hr : 1 < r) (hc : n.Coprime r) :
    D < orderOf (n : ZMod r) ↔ ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1 := by
  haveI : NeZero r := ⟨by omega⟩
  have hd (k : ℕ) : r ∣ n ^ k - 1 ↔ orderOf (n : ZMod r) ∣ k := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
      Nat.cast_pow, Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]
  constructor
  · exact fun h k hk hkD hdiv ↦ h.not_ge ((Nat.le_of_dvd hk ((hd k).mp hdiv)).trans hkD)
  · intro h
    have ho := ((ZMod.isUnit_iff_coprime n r).mpr hc).isOfFinOrder.orderOf_pos
    exact lt_of_not_ge fun hle ↦ h _ ho hle ((hd _).mpr (dvd_refl _))

theorem frequency_order_gt {n r D : ℕ} (hn : 1 < n) (hr : 1 < r) (hc : n.Coprime r)
    (h : ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1) :
    D < orderOf (n : ZMod r) :=
  (frequency_order_iff hn hr hc).mpr h

/-- The modulus must exceed the tested exponent range. -/
theorem frequency_modulus_gt {n r D : ℕ} (hn : 1 < n) (hr : 1 < r) (hc : n.Coprime r)
    (h : ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1) :
    D < r := by
  haveI : NeZero r := ⟨by omega⟩
  exact (frequency_order_gt hn hr hc h).trans_le
    (orderOf_le_card_univ.trans_eq (ZMod.card r))

/-- Two iterates coincide exactly when their indices are congruent modulo the order. -/
theorem frequency_orbit_eq_iff {n r i j : ℕ} (hr : 1 < r) (hc : n.Coprime r)
    {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z r) :
    z ^ (n ^ i) = z ^ (n ^ j) ↔ i ≡ j [MOD orderOf (n : ZMod r)] := by
  haveI : NeZero r := ⟨by omega⟩
  have hf := ((ZMod.isUnit_iff_coprime n r).mpr hc).isOfFinOrder
  rw [(hz.isOfFinOrder (by omega)).pow_eq_pow_iff_modEq, ← hz.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, hf.pow_eq_pow_iff_modEq]

/-- The entire orbit has exactly as many points as the multiplicative order. -/
theorem frequency_orbit_ncard {n r : ℕ} (hr : 1 < r) (hc : n.Coprime r)
    {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z r) :
    (Set.range (fun j : ℕ ↦ z ^ (n ^ j))).ncard = orderOf (n : ZMod r) := by
  haveI : NeZero r := ⟨by omega⟩
  let t := orderOf (n : ZMod r)
  have ht : 0 < t := ((ZMod.isUnit_iff_coprime n r).mpr hc).isOfFinOrder.orderOf_pos
  let f (i : Fin t) := z ^ (n ^ i.val)
  have hinj : Function.Injective f := fun i j h ↦
    Fin.ext (((frequency_orbit_eq_iff hr hc hz).mp h).eq_of_lt_of_lt i.isLt j.isLt)
  have he : Set.range (fun j : ℕ ↦ z ^ (n ^ j)) = Set.range f := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i % t, Nat.mod_lt _ ht⟩, (frequency_orbit_eq_iff hr hc hz).mpr ?_⟩
      exact Nat.mod_mod i t
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
  rw [he, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- The tested prefix, including index zero, contains no repeated point. -/
theorem frequency_orbit_injective {n r D : ℕ} (hn : 1 < n) (hr : 1 < r)
    (hc : n.Coprime r) (h : ∀ k : ℕ, 0 < k → k ≤ D → ¬ r ∣ n ^ k - 1)
    {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z r) :
    Set.InjOn (fun j : ℕ ↦ z ^ (n ^ j)) (Set.Iic D) := by
  have ht := frequency_order_gt hn hr hc h
  intro i hi j hj he
  exact ((frequency_orbit_eq_iff hr hc hz).mp he).eq_of_lt_of_lt
    ((Set.mem_Iic.mp hi).trans_lt ht) ((Set.mem_Iic.mp hj).trans_lt ht)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.frequency_order_iff
#print axioms CompactDualSpectrum.frequency_order_gt
#print axioms CompactDualSpectrum.frequency_modulus_gt
#print axioms CompactDualSpectrum.frequency_orbit_eq_iff
#print axioms CompactDualSpectrum.frequency_orbit_ncard
#print axioms CompactDualSpectrum.frequency_orbit_injective
