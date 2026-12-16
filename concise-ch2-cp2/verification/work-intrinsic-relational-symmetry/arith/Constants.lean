namespace Concise.Front

theorem constant : oldType% IsCauSeq.const := by
  intro F R f₁ f₂ f₃ r v iv x ε p
  refine ⟨0,fun _ _ => ?_⟩
  change v (x-x) < ε
  rw [sub_self, IsAbsoluteValue.abv_zero v]
  exact p

theorem addEquiv : oldType% CauSeq.add_equiv_add := by
  intro F R f₁ f₂ f₃ r v iv a b c d h k ε p
  obtain ⟨δ,q,e⟩ := splitRadius p
  obtain ⟨i,hi⟩ := h δ q
  obtain ⟨j,hj⟩ := k δ q
  refine ⟨i+j,fun n hn => ?_⟩
  change v ((a n+c n)-(b n+d n)) < ε
  rw [addDiff]
  exact closeSum v e (hi n (Nat.le_trans (Nat.le_add_right i j) hn))
    (hj n (Nat.le_trans (Nat.le_add_left j i) hn))

theorem negEquiv : oldType% CauSeq.neg_equiv_neg := by
  intro F R f₁ f₂ f₃ r v iv a b h ε p
  obtain ⟨i,hi⟩ := h ε p
  refine ⟨i,fun n hn => ?_⟩
  change v (-a n - -b n) < ε
  have e : -a n - -b n = -(a n - b n) := by
    rw [negDiff,sub_eq_add_neg,neg_neg,add_comm,sub_eq_add_neg]
  rw [e,negNorm v]
  exact hi n hn

end Concise.Front
