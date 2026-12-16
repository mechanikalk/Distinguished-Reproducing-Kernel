namespace Concise.Front
attribute [local instance 3000] CommRing.toRing Rat.commRing

/-- This statement only asks for one experiment on raw sequences.
    Its truth value must be literally the same proposition on
    equivalent sequences. -/
def rawTest : Prop :=
  ∃ P : Sequences → Prop, P 0 ∧ ¬ P 1 ∧ ∀ {a b}, a ≈ b → P a = P b

def classTest : Prop :=
  ∀ a : Sequences, ∃ P : Sequences → Prop, P a ∧ (∀ b, P b → a ≈ b) ∧
    ∀ {b c}, b ≈ c → P b = P c

theorem testSeparate (h : rawTest) : directSeparation := by
  obtain ⟨P,zero,one,same⟩ := h
  intro e
  have p : P 1 = P 0 := congrArg (Quot.lift P (fun _ _ q => same q)) e
  exact one (Eq.mpr p zero)

theorem testClass (h : classTest) : readSequences := by
  intro a b e
  obtain ⟨P,p,w,stable⟩ := h a
  have q : P a = P b := congrArg (Quot.lift P (fun _ _ r => stable r)) e
  exact w b (Eq.mp q p)

theorem classify (h : soundSequences) (k : readSequences) : classTest :=
  fun a => ⟨fun x => stored a = stored x, rfl, fun _ p => k p,
    fun {_ _} p => congrArg (fun q => stored a = q) (h p)⟩

theorem testFromSeparation (h : soundSequences) (k : directSeparation) : rawTest :=
  ⟨fun x => stored x = stored 0, rfl, k,
    fun {_ _} p => congrArg (fun q => q = stored 0) (h p)⟩

theorem oneTestAll (h : soundSequences) : rawTest ↔ classTest :=
  ⟨fun q => classify h ((equalityReadback h).mpr (testSeparate q)),
   fun q => testFromSeparation h ((equalityReadback h).mp (testClass q))⟩

theorem oneTestEight (h : binaryCompatibility.{1,1,1}) : rawTest ↔ residual :=
  (oneTestAll (compatibilitySound h)).trans
    ((show classTest ↔ readSequences from ⟨testClass,classify (compatibilitySound h)⟩).trans
      (readbackResidual h).symm)

/-- Propositional extensionality supplies the stronger family of
    observations, even without assuming any quotient soundness. -/
theorem testExt (h : ∀ P Q : Prop, (P ↔ Q) → P=Q) : classTest := by
  intro a
  refine ⟨fun x => a ≈ x, Setoid.refl _, fun _ p => p, ?_⟩
  intro x y e
  exact h _ _ ⟨fun p => Setoid.trans p e,fun p => Setoid.trans p (Setoid.symm e)⟩

theorem separateExt (h : ∀ P Q : Prop, (P ↔ Q) → P=Q) : separatesConstants :=
  directComplex.mp (fun e => discriminate (testClass (testExt h) e))

theorem eightSufficient (h : ∀ P Q : Prop, (P ↔ Q) → P=Q)
    (j : forgetInverse.{1,1,1}) : residual :=
  (projectionResidual j).mpr (separateExt h)

end Concise.Front
