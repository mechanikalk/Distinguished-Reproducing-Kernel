import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Basic

/-!
# Ambiguity under an exchange of opposite pairs

The two labels in one opposite pair may be exchanged with those in
another pair without disturbing injectivity, the range, or equivariance
under negation. All prescribed labels outside the four points are fixed.
The anchor set need not be stable under negation.
-/

namespace CompactDualSpectrum.Readout

variable {A B : Type*} [AddCommGroup A]

/-- Exchange x with y and simultaneously exchange their negatives. -/
noncomputable def swapPairs (x y : A) : Equiv.Perm A := by
  classical
  exact (Equiv.swap x y).trans (Equiv.swap (-x) (-y))

theorem swapPairs_fixed {x y z : A} (hx : z ≠ x) (hnx : z ≠ -x)
    (hy : z ≠ y) (hny : z ≠ -y) : swapPairs x y z = z := by
  classical
  rw [swapPairs, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hx hy,
    Equiv.swap_apply_of_ne_of_ne hnx hny]

theorem swapPairs_values {x y : A} (hx : x ≠ -x) (hy : y ≠ -y) (hxy : x ≠ -y) :
    swapPairs x y x = y ∧ swapPairs x y y = x ∧
      swapPairs x y (-x) = -y ∧ swapPairs x y (-y) = -x := by
  classical
  have hyx : y ≠ -x := fun he => hxy (by rw [he, neg_neg])
  simp only [swapPairs, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hyx hy, Equiv.swap_apply_of_ne_of_ne hx hxy,
    Equiv.swap_apply_of_ne_of_ne hx.symm hyx.symm,
    Equiv.swap_apply_of_ne_of_ne hxy.symm hy.symm, and_self]

theorem swapPairs_neg {x y : A} (hx : x ≠ -x) (hy : y ≠ -y) (hxy : x ≠ -y)
    (z : A) : swapPairs x y (-z) = -swapPairs x y z := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := swapPairs_values hx hy hxy
  by_cases hzx : z = x
  · rw [hzx, h₁, h₃]
  by_cases hzy : z = y
  · rw [hzy, h₂, h₄]
  by_cases hnx : z = -x
  · rw [hnx, neg_neg, h₁, h₃, neg_neg]
  by_cases hny : z = -y
  · rw [hny, neg_neg, h₂, h₄, neg_neg]
  rw [swapPairs_fixed hzx hnx hzy hny]
  exact swapPairs_fixed (fun e => hnx (neg_eq_iff_eq_neg.mp e)) (neg_injective.ne hzx)
    (fun e => hny (neg_eq_iff_eq_neg.mp e)) (neg_injective.ne hzy)

/-- Every specified label is preserved, including a generator if it is
an anchor. Only the four free points are changed. -/
theorem anchor_ambiguity (F : A → B) (S : B → B) (hi : Function.Injective F)
    (he : ∀ z, F (-z) = S (F z)) (anchors : Set A) (x y : A)
    (hx : x ≠ -x) (hy : y ≠ -y) (hxy : x ≠ y) (hop : x ≠ -y)
    (hfree : Disjoint anchors ({x, -x, y, -y} : Set A)) :
    ∃ G : A → B, Function.Injective G ∧ Set.range G = Set.range F ∧
      (∀ z, G (-z) = S (G z)) ∧ (∀ z ∈ anchors, G z = F z) ∧ G 0 = F 0 ∧
      G x = F y ∧ G y = F x ∧ G ≠ F := by
  have hfix (z : A) (hz : z ∉ ({x, -x, y, -y} : Set A)) : swapPairs x y z = z := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact swapPairs_fixed hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have h₀ : swapPairs x y 0 = 0 := by
    have hx0 : x ≠ 0 := fun h => hx (by rw [h, neg_zero])
    have hy0 : y ≠ 0 := fun h => hy (by rw [h, neg_zero])
    exact swapPairs_fixed hx0.symm (neg_ne_zero.mpr hx0).symm
      hy0.symm (neg_ne_zero.mpr hy0).symm
  obtain ⟨h₁, h₂, _, _⟩ := swapPairs_values hx hy hop
  refine ⟨F ∘ swapPairs x y, hi.comp (swapPairs x y).injective,
    (swapPairs x y).surjective.range_comp F, ?_, ?_, congrArg F h₀, congrArg F h₁,
    congrArg F h₂, ?_⟩
  · intro z
    simp only [Function.comp_apply, swapPairs_neg hx hy hop, he]
  · intro z hz
    exact congrArg F (hfix z (Set.disjoint_left.mp hfree hz))
  · intro h
    exact hxy (hi ((congrFun h x).symm.trans (congrArg F h₁)))

#print axioms swapPairs_fixed
#print axioms swapPairs_values
#print axioms swapPairs_neg
#print axioms anchor_ambiguity

end CompactDualSpectrum.Readout
