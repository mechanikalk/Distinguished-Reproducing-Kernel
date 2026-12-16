namespace Concise.Front
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

/-- Equivalence is stable under double negation. At a given positive
    tolerance a counterexample after the Cauchy cutoff gives a tail
    uniformly separated from zero. -/
theorem cauchyStable {a b : Sequences} (h : ¬¬ a ≈ b) : a ≈ b := by
  intro ε pos
  apply fixedGap abs (a-b) pos
  intro δ p k gap
  apply h
  intro t
  obtain ⟨i,q⟩ := t δ p
  exact not_lt_of_ge (gap (k+i) (Nat.le_add_right _ _)) (q _ (Nat.le_add_left _ _))

/-- Testing equality of two constant Boolean functions expresses
    negation using a domain in Type, even for an input in Prop. -/
def against (P : Prop) : Prop :=
  (fun _ : PLift P => true) = (fun _ => false)

theorem againstNo {P : Prop} (q : against P) : ¬P :=
  fun p => Bool.noConfusion (congrFun q ⟨p⟩)

theorem againstYes (ext : typeExt) {P : Prop} (q : ¬P) : against P :=
  ext fun p => (q p.down).elim

theorem againstFalse (r : numeralRule.{0}) {P : Prop} (p : P) : against P = False :=
  ruleFalse r (fun h => againstNo h p)

/-- Only a split on equivalence of rational Cauchy sequences is used,
    with no decision procedure needed. -/
def cauchySplit : Prop := ∀ a b : Sequences, a ≈ b ∨ ¬ a ≈ b

theorem identifyEveryClass (r : numeralRule.{0}) (ext : typeExt)
    (split : cauchySplit) : classTest := by
  intro a
  refine ⟨fun b => against (against (a ≈ b)),?_,?_,?_⟩
  · exact againstYes ext (fun n => againstNo n (Setoid.refl _))
  · exact fun b p => cauchyStable (fun no => againstNo p (againstYes ext no))
  intro b c e
  cases split a b with
  | inl p =>
    exact congrArg against ((againstFalse r p).trans (againstFalse r (Setoid.trans p e)).symm)
  | inr n =>
    have m : ¬a ≈ c := fun t => n (Setoid.trans t (Setoid.symm e))
    exact (againstFalse r (againstYes ext n)).trans (againstFalse r (againstYes ext m)).symm

theorem splitFromWeak (weak : ∀ P : Prop, ¬P ∨ ¬¬P) : cauchySplit := by
  intro a b
  cases weak (a ≈ b) with
  | inl no => exact .inr no
  | inr yes => exact .inl (cauchyStable yes)

theorem classConsequences (ext : typeExt) (all : classTest) : readSequences ∧ residual := by
  have read : readSequences := testClass all
  have sep := directComplex.mp (fun e => discriminate (read e))
  exact ⟨read,residualReduction.mpr ⟨assignmentConsequence ext,sep,tailConsequence ext⟩⟩

theorem reducedRules (r : numeralRule.{0}) (ext : typeExt) (split : cauchySplit) :
    classTest ∧ readSequences ∧ residual :=
  have test := identifyEveryClass r ext split
  ⟨test, classConsequences ext test⟩

theorem threeInstances (r : numeralRule.{0}) (f : functionRule.{1,1}) (d : divisionRule.{0}) :
    classTest ∧ readSequences ∧ residual :=
  reducedRules r (fun {_ _ _ _} p => ruleExt f p) (splitFromWeak (division_weak d (ruleExt f)))

end Concise.Front
