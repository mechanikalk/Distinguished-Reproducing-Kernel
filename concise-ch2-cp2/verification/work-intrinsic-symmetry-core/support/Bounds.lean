namespace Concise.Front
universe u_1 u_2

section
variable {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [Field F] [IsStrictOrderedRing F] in
theorem finiteMaximum (g : Nat → F) (x : F) (k : Nat) :
    ∃ b : F, x ≤ b ∧ ∀ n, n < k → g n ≤ b := by
  induction k with
  | zero => exact ⟨x, le_refl _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨b,p,t⟩ := ih
    refine ⟨max b (g k),le_trans p (highLeft _ _),fun i h => ?_⟩
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => subst i; exact highRight _ _
    | inr e => exact le_trans (t i e) (highLeft _ _)

theorem positiveUnit : (0:F) < 1 := by
  apply lt_of_le_of_ne ZeroLEOneClass.zero_le_one
  intro e
  obtain ⟨x,y,h⟩ := @exists_pair_ne F (@DivisionRing.toNontrivial F (@Field.toDivisionRing F _))
  have z (v:F) : v=0 := by
    have q := mul_one v
    rw [← e,mul_zero] at q
    exact q.symm
  exact h ((z x).trans (z y).symm)

theorem aboveOne (x : F) : x < x+1 := by
  apply lt_of_not_ge
  intro h
  have m := weak h (le_refl (-x))
  rw [add_comm x 1,add_assoc,add_neg_cancel,add_zero] at m
  exact not_lt_of_ge m positiveUnit

end

theorem allBoundAbove : oldType% CauSeq.bounded' := by
  intro F R f₁ f₂ f₃ r v iv a x
  obtain ⟨M,_,k,t⟩ := tailBound a (show (0:F)<1 from positiveUnit)
  obtain ⟨b,p,w⟩ := finiteMaximum (fun n => v (a n)) (max M x) k
  refine ⟨b+1,lt_of_le_of_lt (le_trans (highRight _ _) p) (aboveOne _),fun n => ?_⟩
  apply lt_of_le_of_lt _ (aboveOne _)
  cases Nat.lt_or_ge n k with
  | inl h => exact w n h
  | inr h => exact le_trans (t n h) (le_trans (highLeft _ _) p)

theorem allBound : oldType% CauSeq.bounded := by
  intro F R f₁ f₂ f₃ r v iv a
  obtain ⟨M,_,h⟩ := allBoundAbove a 0
  exact ⟨M,h⟩

theorem positiveSum : oldType% CauSeq.add_pos := by
  intro F f₁ f₂ f₃ a b h k
  obtain ⟨x,p,i,t⟩ := h
  obtain ⟨y,q,j,w⟩ := k
  have z := strict p q
  rw [zero_add] at z
  refine ⟨x+y,z,i+j,fun n hn => ?_⟩
  exact weak (t n (Nat.le_trans (Nat.le_add_right _ _) hn))
    (w n (Nat.le_trans (Nat.le_add_left _ _) hn))

theorem positiveProduct : oldType% CauSeq.mul_pos := by
  intro F f₁ f₂ f₃ a b h k
  obtain ⟨x,p,i,t⟩ := h
  obtain ⟨y,q,j,w⟩ := k
  refine ⟨x*y,mul_pos p q,i+j,fun n hn => ?_⟩
  exact growProduct p q (t n (Nat.le_trans (Nat.le_add_right _ _) hn))
    (w n (Nat.le_trans (Nat.le_add_left _ _) hn))

theorem positivePersists : oldType% CauSeq.not_limZero_of_pos := by
  intro F f₁ f₂ f₃ a h k
  obtain ⟨x,p,i,t⟩ := h
  obtain ⟨j,w⟩ := k x p
  exact not_lt_of_ge (le_trans (t (i+j) (Nat.le_add_right i j))
    (highLeft _ _)) (w _ (Nat.le_add_left j i))

theorem positivePerturbed : oldType% CauSeq.pos_add_limZero := by
  intro F f₁ f₂ f₃ a b h k
  obtain ⟨x,p,i,t⟩ := h
  obtain ⟨δ,q,e⟩ := splitRadius p
  obtain ⟨j,w⟩ := k δ q
  refine ⟨δ,q,i+j,fun n hn => ?_⟩
  have u : -b n ≤ δ :=
    le_trans (highRight _ _) (le_of_lt (w n (Nat.le_trans (Nat.le_add_left _ _) hn)))
  have z := weak u (le_refl (b n))
  rw [neg_add_cancel] at z
  have g := weak (le_refl δ) z
  rw [add_zero,← add_assoc,e] at g
  exact le_trans g (weak (t _ (Nat.le_trans (Nat.le_add_right _ _) hn)) (le_refl _))

end Concise.Front
