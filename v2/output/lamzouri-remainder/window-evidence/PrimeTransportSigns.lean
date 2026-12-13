import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Realizing negation as a sign change in the 3-adic field

A distinct positive integer labels each pair of nonzero opposite points.
One member receives that value and the other its negative. This construction
uses arbitrary labels and asserts no compatibility with addition.
-/

namespace CompactDualSpectrum.Transport

variable {A : Type*} [AddCommGroup A]

/-- The only fixed point can be zero, and this condition suffices for
an injective coordinate intertwining negation with multiplication by -1.
Countability suffices, in particular for every finite group. -/
theorem exists_sign_coordinate [Countable A] (h : ∀ x : A, -x = x → x = 0) :
    ∃ z : A → ℚ_[3], Function.Injective z ∧ ∀ x, z (-x) = -z x := by
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat A
  let w : A → ℤ := fun x =>
    if i x < i (-x) then (i x : ℤ) + 1
    else if i (-x) < i x then -((i (-x) : ℤ) + 1) else 0
  have hw : Function.Injective w := by
    intro x y hxy
    have hc : i x = i y ∨ i (-x) = i (-y) ∨ (i (-x) = i x ∧ i (-y) = i y) := by
      unfold w at hxy
      split_ifs at hxy <;> omega
    rcases hc with he | he | ⟨hx, hy⟩
    · exact hi he
    · exact neg_injective (hi he)
    · exact (h x (hi hx)).trans (h y (hi hy)).symm
  have hs (x : A) : w (-x) = -w x := by
    simp only [w, neg_neg]
    split_ifs <;> omega
  refine ⟨fun x => (w x : ℚ_[3]), Int.cast_injective.comp hw, ?_⟩
  intro x
  simp only [hs, Int.cast_neg]

/-- For countable groups, this sign coordinate exists exactly when two-torsion is trivial. -/
theorem sign_coordinate_iff [Countable A] :
    (∃ z : A → ℚ_[3], Function.Injective z ∧ ∀ x, z (-x) = -z x) ↔
    ∀ x : A, -x = x → x = 0 := by
  refine ⟨?_, exists_sign_coordinate⟩
  rintro ⟨z, hz, hs⟩
  have fixed (x : A) (hx : -x = x) : z x = 0 := by
    have he : z x = -z x := (congrArg z hx).symm.trans (hs x)
    have ht : 2 * z x = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact he
    exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
  intro x hx
  exact hz ((fixed x hx).trans (fixed 0 neg_zero).symm)

/-- On a cyclic subgroup killed by an odd integer, only zero is its own negative. -/
theorem zmultiples_neg_fixed (G : A) {n : ℕ} (hn : Odd n) (hG : n • G = 0)
    (x : AddSubgroup.zmultiples G) (hx : -x = x) : x = 0 := by
  have hnx : n • x = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
    rw [← hk, smul_comm, hG, smul_zero]
  have htwo : (2 : ℕ) • x = 0 := by
    rw [two_nsmul]
    simpa only [hx] using neg_add_cancel x
  obtain ⟨k, rfl⟩ := hn
  rwa [add_smul, Nat.mul_comm, mul_smul, htwo, smul_zero, one_smul, zero_add] at hnx

/-- A sign coordinate on any cyclic subgroup of odd order. -/
theorem zmultiples_sign_coordinate (G : A) (hG : Odd (addOrderOf G)) :
    ∃ z : AddSubgroup.zmultiples G → ℚ_[3], Function.Injective z ∧ ∀ x, z (-x) = -z x := by
  haveI : Countable (AddSubgroup.zmultiples G) :=
    Set.countable_range (fun k : ℤ => k • G)
  exact exists_sign_coordinate (zmultiples_neg_fixed G hG (addOrderOf_nsmul_eq_zero G))

#print axioms exists_sign_coordinate
#print axioms sign_coordinate_iff
#print axioms zmultiples_neg_fixed
#print axioms zmultiples_sign_coordinate

end CompactDualSpectrum.Transport
