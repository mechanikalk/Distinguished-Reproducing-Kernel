namespace Concise.Front

def typeExt : Prop :=
  ∀ {α β : Type} {f g : α → β}, (∀ i, f i = g i) → f = g

theorem functionConsequence (h : setoidSound.{1}) : typeExt := by
  intro α β f g p
  let s : Setoid (α → β) := {
    r := fun a b => ∀ i, a i = b i
    iseqv := ⟨fun _ _ => rfl,fun t i => (t i).symm,fun t u i => (t i).trans (u i)⟩ }
  let evaluate : Quot s.r → α → β := fun q i =>
    Quot.lift (fun a : α → β => a i) (fun _ _ e => e i) q
  exact congrArg evaluate (@h _ s f g p)

theorem inversionConsequence (h : typeExt) : inverseUnique.{0} := by
  intro α β f g k l r m n
  apply h
  intro i
  exact (congrArg g (n i)).symm.trans (l (k i))

theorem assignmentConsequence (h : typeExt) : selfUpdate := by
  intro ρ i
  apply h
  intro j
  unfold Function.update
  by_cases p : j=i
  · subst j; rw [dif_pos rfl]
  · rw [dif_neg p]

theorem tailConsequence (h : typeExt) : tailConclusion := by
  intro x e
  apply h
  intro i
  obtain ⟨n,p⟩ := i
  cases n
  · exact e.symm
  rename_i n
  cases n
  · rfl
  rename_i n
  cases n
  · rfl
  rename_i n
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 n) p)

theorem binaryResidual (h : binaryCompatibility.{1,1,1}) :
    residual ↔ separatesConstants := by
  have k : typeExt := functionConsequence (binaryBoundary.mp h)
  exact ⟨fun r => (residualReduction.mp r).2.1,
    fun p => residualReduction.mpr ⟨assignmentConsequence k,p,tailConsequence k⟩⟩

theorem binaryInversion (h : binaryCompatibility.{1,1,1}) :
    forgetInverse.{1,1,1} :=
  inverseBoundary.mpr (inversionConsequence (functionConsequence (binaryBoundary.mp h)))

end Concise.Front
