namespace Concise.Front
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

theorem compareRepresentatives {a b c d : Sequences} (ac : a ≈ c) (bd : b ≈ d) :
    a < b ↔ c < d :=
  ⟨fun t => strictBefore (strictAfter (Setoid.symm ac) t) bd,
    fun t => strictBefore (strictAfter ac t) (Setoid.symm bd)⟩

/-- The logical equivalences underlying the three historical proposition
    equalities are already proved. This isolates exactly where the
    stronger equality of propositions would be used. -/
theorem literalConsequences (pe : ∀ P Q : Prop, (P ↔ Q) → P = Q) :
    memLaw.{0} ∧ nodupLaw.{0} ∧ orderTarget := by
  refine ⟨?_,?_,?_⟩
  · intro A a l r p
    exact pe _ _ (permMem (a:=a) p)
  · intro A l r p
    exact pe _ _ (permUnique p)
  · intro a b c d ac bd
    exact pe _ _ (compareRepresentatives ac bd)

theorem remainingConsequences (pe : ∀ P Q : Prop, (P ↔ Q) → P = Q)
    (sound : relationSound.{1}) :
    accessible ∧ classTest ∧ readSequences ∧ residual :=
  fourRules.mp ⟨unaryBoundary.mpr sound,literalConsequences pe⟩

end Concise.Front
