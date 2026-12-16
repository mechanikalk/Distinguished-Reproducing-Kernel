namespace Concise.Front
universe u_1 u_2

theorem noDrift : oldType% CauSeq.cauchy₃ := by
  intro F R f₁ f₂ f₃ r v iv a ε p
  obtain ⟨i,h⟩ := pairClose a.2 p
  exact ⟨i,fun j t k w => h k (Nat.le_trans t w) j t⟩

theorem zeroVanishes : oldType% CauSeq.zero_limZero := by
  intro F R f₁ f₂ f₃ r v iv ε p
  exact ⟨0,fun _ _ => (show v 0 < ε from (IsAbsoluteValue.abv_zero v).symm ▸ p)⟩

theorem sumVanishes : oldType% CauSeq.add_limZero := by
  intro F R f₁ f₂ f₃ r v iv a b h k ε p
  obtain ⟨δ,q,e⟩ := splitRadius p
  obtain ⟨i,t⟩ := h δ q
  obtain ⟨j,w⟩ := k δ q
  refine ⟨i+j,fun n hn => ?_⟩
  exact closeSum v e (t n (Nat.le_trans (Nat.le_add_right _ _) hn))
    (w n (Nat.le_trans (Nat.le_add_left _ _) hn))

theorem minusVanishes : oldType% CauSeq.neg_limZero := by
  intro F R f₁ f₂ f₃ r v iv a h ε p
  obtain ⟨i,t⟩ := h ε p
  refine ⟨i,fun n hn => ?_⟩
  change v (-a n) < ε
  rw [negNorm v]
  exact t n hn

theorem rightVanishes : oldType% CauSeq.mul_limZero_right := by
  intro F R f₁ f₂ f₃ r v iv a b h ε p
  obtain ⟨M,m,i,t⟩ := tailBound a p
  obtain ⟨δ,q,e⟩ := scaledRadius m p
  obtain ⟨j,w⟩ := h δ q
  refine ⟨i+j,fun n hn => ?_⟩
  change v (a n*b n) < ε
  rw [IsAbsoluteValue.abv_mul v]
  exact smallFactor (t n (Nat.le_trans (Nat.le_add_right _ _) hn)) m
    (IsAbsoluteValue.abv_nonneg _ _) (w n (Nat.le_trans (Nat.le_add_left _ _) hn)) e

theorem leftVanishes : oldType% CauSeq.mul_limZero_left := by
  intro F R f₁ f₂ f₃ r v iv a b h ε p
  obtain ⟨i,t⟩ := rightVanishes b h ε p
  refine ⟨i,fun n hn => ?_⟩
  have e : v (b n*a n) < ε := t n hn
  change v (a n*b n) < ε
  rw [IsAbsoluteValue.abv_mul v,mul_comm,← IsAbsoluteValue.abv_mul v]
  exact e

theorem constantZero : oldType% CauSeq.const_limZero := by
  intro F R f₁ f₂ f₃ r v iv x
  constructor
  · intro h
    apply (IsAbsoluteValue.abv_eq_zero v).mp
    apply le_antisymm _ (IsAbsoluteValue.abv_nonneg v x)
    apply le_of_not_gt
    intro bad
    obtain ⟨i,k⟩ := h _ bad
    exact not_lt_of_ge (le_refl _) (k i (Nat.le_refl _))
  · intro h
    subst x
    exact zeroVanishes

theorem constantSame : oldType% CauSeq.const_equiv := by
  intro F R f₁ f₂ f₃ r v iv x y
  constructor
  · intro h
    have e : x-y=0 := (@constantZero F R f₁ f₂ f₃ r v iv (x-y)).mp h
    have t := sub_add_cancel x y
    rw [e,zero_add] at t
    exact t.symm
  · intro e
    subst x; exact Setoid.refl _

theorem sameVanishes : oldType% CauSeq.equiv._proof_2 := by
  intro F R f₁ f₂ f₃ r v iv x
  exact Setoid.refl x

theorem reverseVanishes : oldType% CauSeq.equiv._proof_3 := by
  intro F R f₁ f₂ f₃ r v iv x y h
  exact Setoid.symm (show x ≈ y from h)

theorem chainVanishes : oldType% CauSeq.equiv._proof_4 := by
  intro F R f₁ f₂ f₃ r v iv x y z h k
  exact Setoid.trans (show x ≈ y from h) (show y ≈ z from k)

section
variable {F : Type u_1} {R : Type u_2} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Ring R] {v : R → F} [IsAbsoluteValue v]

theorem vanishIff {a : CauSeq R v} : a ≈ 0 ↔ a.LimZero := by
  constructor
  · intro h ε p
    obtain ⟨i,t⟩ := h ε p
    refine ⟨i, fun n hn => ?_⟩
    have e : v (a n - 0) < ε := t n hn
    rw [sub_eq_add_neg,neg_zero,add_zero] at e
    exact e
  · intro h ε p
    obtain ⟨i,t⟩ := h ε p
    refine ⟨i, fun n hn => ?_⟩
    change v (a n - 0) < ε
    rw [sub_eq_add_neg,neg_zero,add_zero]
    exact t n hn

theorem subtractSame (a b : CauSeq R v) : a-b ≈ a + -b := by
  intro ε p
  refine ⟨0,fun n _ => ?_⟩
  change v ((a n-b n)-(a n + -b n)) < ε
  rw [sub_eq_add_neg (a n),sub_self,IsAbsoluteValue.abv_zero v]
  exact p

end

theorem equivalentLimit : oldType% CauSeq.limZero_congr := by
  intro F R f₁ f₂ f₃ r v iv x y h
  exact ⟨fun t => vanishIff.mp (Setoid.trans (Setoid.symm h) (vanishIff.mpr t)),
    fun t => vanishIff.mp (Setoid.trans h (vanishIff.mpr t))⟩

theorem subtractRespect : oldType% CauSeq.sub_equiv_sub := by
  intro F R f₁ f₂ f₃ r v iv a b c d h k
  exact Setoid.trans (subtractSame _ _)
    (Setoid.trans (CauSeq.add_equiv_add h (CauSeq.neg_equiv_neg k))
      (Setoid.symm (subtractSame _ _)))

end Concise.Front
