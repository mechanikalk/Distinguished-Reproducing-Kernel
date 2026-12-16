namespace Concise.Front
universe u_1 u_2

theorem strictAfter : oldType% CauSeq.lt_of_eq_of_lt := by
  intro F f₁ f₂ f₃ a b c h k
  obtain ⟨δ,p,i,t⟩ := positivePerturbed (f:=c-b) (g:=b-a) k (Setoid.symm h)
  refine ⟨δ,p,i,fun n hn => ?_⟩
  have u : δ ≤ (c n-b n)+(b n-a n) := t n hn
  rw [sub_add_sub_cancel] at u
  exact u

theorem strictBefore : oldType% CauSeq.lt_of_lt_of_eq := by
  intro F f₁ f₂ f₃ a b c h k
  obtain ⟨δ,p,i,t⟩ := positivePerturbed (f:=b-a) (g:=c-b) h (Setoid.symm k)
  refine ⟨δ,p,i,fun n hn => ?_⟩
  have u : δ ≤ (b n-a n)+(c n-b n) := t n hn
  rw [add_comm,sub_add_sub_cancel] at u
  exact u

theorem strictSequenceChain : oldType% CauSeq.lt_trans := by
  intro F f₁ f₂ f₃ a b c h k
  obtain ⟨δ,p,i,t⟩ := positiveSum (f:=c-b) (g:=b-a) k h
  refine ⟨δ,p,i,fun n hn => ?_⟩
  have u : δ ≤ (c n-b n)+(b n-a n) := t n hn
  rw [sub_add_sub_cancel] at u
  exact u

theorem neverStrict : oldType% CauSeq.lt_irrefl := by
  intro F f₁ f₂ f₃ a h
  exact positivePersists (f:=a-a) h (Setoid.refl a)

theorem weakAfter : oldType% CauSeq.le_of_eq_of_le := by
  intro F f₁ f₂ f₃ a b c h k
  cases k with
  | inl t => exact Or.inl (strictAfter h t)
  | inr t => exact Or.inr (Setoid.trans h t)

theorem weakBefore : oldType% CauSeq.le_of_le_of_eq := by
  intro F f₁ f₂ f₃ a b c h k
  cases h with
  | inl t => exact Or.inl (strictBefore t k)
  | inr t => exact Or.inr (Setoid.trans t k)

theorem preChain : oldType% CauSeq.instPreorderAbs._proof_2 := by
  intro F f₁ f₂ f₃ a b c h k
  cases h with
  | inl t =>
    cases k with
    | inl u => exact .inl (strictSequenceChain t u)
    | inr u => exact .inl (strictBefore t u)
  | inr t => exact weakAfter t k

theorem preStrict : oldType% CauSeq.instPreorderAbs._proof_3 := by
  intro F f₁ f₂ f₃ a b
  constructor
  · intro h
    refine ⟨.inl h,?_⟩
    intro k
    cases k with
    | inl t => exact neverStrict (strictSequenceChain h t)
    | inr t => exact neverStrict (strictBefore h t)
  · rintro ⟨h,k⟩
    cases h with
    | inl t => exact t
    | inr t => exact (k (.inr (Setoid.symm t))).elim

theorem weakAntisymmetric : oldType% CauSeq.le_antisymm := by
  intro F f₁ f₂ f₃ a b h k
  cases h with
  | inl t => exact (((preStrict a b).mp t).2 k).elim
  | inr t => exact t

theorem scalarPowers : oldType% CauSeq.instPowNat._proof_1 := by
  intro F R f₁ f₂ f₃ r v iv a n i
  induction n with
  | zero => exact (pow_zero (a i)).symm
  | succ n ih =>
    change (npowRec n a) i * a i = _
    rw [ih,pow_succ]

theorem subtractPositive : oldType% sub_pos := by
  intro A g l m x y
  constructor
  · intro t
    have h := add_lt_add_left t y
    rw [zero_add,sub_add_cancel] at h
    exact h
  · intro t
    have h := add_lt_add_left t (-y)
    rw [add_neg_cancel,← sub_eq_add_neg] at h
    exact h

theorem subtractNonnegative : oldType% sub_nonneg := by
  intro A g l m x y
  constructor
  · intro t
    have h := add_le_add_left t y
    rw [zero_add,sub_add_cancel] at h
    exact h
  · intro t
    have h := add_le_add_left t (-y)
    rw [add_neg_cancel,← sub_eq_add_neg] at h
    exact h

theorem strictConstant : oldType% CauSeq.const_lt := by
  intro F f₁ f₂ f₃ x y
  constructor
  · rintro ⟨δ,p,i,h⟩
    have t : (0:F) < y-x := lt_of_lt_of_le p (h i (Nat.le_refl _))
    apply lt_of_not_ge
    intro bad
    have m := weak bad (le_refl (-x))
    rw [add_neg_cancel,← sub_eq_add_neg] at m
    exact not_lt_of_ge m t
  · intro h
    have q : (0:F) < y-x := by
      apply lt_of_not_ge
      intro bad
      have m := weak bad (le_refl x)
      rw [zero_add,sub_add_cancel] at m
      exact not_lt_of_ge m h
    exact ⟨y-x,q,0,fun _ _ => le_refl _⟩

theorem weakConstant : oldType% CauSeq.const_le := by
  intro F f₁ f₂ f₃ x y
  constructor
  · intro t
    cases t with
    | inl h => exact le_of_lt (strictConstant.mp h)
    | inr h => exact le_of_eq (constantSame.mp h)
  intro h
  by_cases e : x=y
  · exact Or.inr (constantSame.mpr e)
  exact Or.inl (strictConstant.mpr (lt_of_le_of_ne h e))

end Concise.Front
