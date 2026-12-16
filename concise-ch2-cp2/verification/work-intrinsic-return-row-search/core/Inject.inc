/- Use implications on constructor equality. No equality of propositions. -/
theorem NFormula.conj.inj {a b c d : NFormula}
    (h : NFormula.conj a b = NFormula.conj c d) : a = c ∧ b = d := by
  cases h
  exact ⟨rfl,rfl⟩

theorem NFormula.neg.inj {a b : NFormula}
    (h : NFormula.neg a = NFormula.neg b) : a = b := by
  cases h
  rfl

theorem NFormula.existsReg.inj {i j : Nat} {a b : NFormula}
    (h : NFormula.existsReg i a = NFormula.existsReg j b) : i = j ∧ a = b := by
  cases h
  exact ⟨rfl,rfl⟩
