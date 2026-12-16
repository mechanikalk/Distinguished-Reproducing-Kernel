namespace Concise.Front
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

abbrev Sequences := CauSeq Rat abs
abbrev stored (a : Sequences) := CauSeq.Completion.mk a
def soundSequences : Prop := ∀ {a b : Sequences}, a ≈ b → stored a = stored b
def readSequences : Prop := ∀ {a b : Sequences}, stored a = stored b → a ≈ b
def directSeparation : Prop := stored (1:Sequences) ≠ stored (0:Sequences)

/-- Projection to the first component and the embedding of a real
    into that component need no arithmetic on the quotient. -/
theorem directComplex : directSeparation ↔ separatesConstants := by
  constructor
  · intro h e
    have a : (1:Real) = 0 := congrArg Complex.re e
    exact h (congrArg Real.cauchy (Real.ofCauchy_one.trans (a.trans Real.ofCauchy_zero.symm)))
  · intro h e
    have a : (1:Real) = 0 := Real.ofCauchy_one.symm.trans
      ((congrArg Real.ofCauchy e).trans Real.ofCauchy_zero)
    exact h (congrArg Complex.ofReal a)

theorem discriminate : ¬ (1:Sequences) ≈ (0:Sequences) := by
  intro h
  have p : (0:Rat) < 1 := rfl
  obtain ⟨i,q⟩ := h _ p
  have t : |(1:Rat)-0| < 1 := q i (Nat.le_refl i)
  have z : (1:Rat)-0=1 := by rw [sub_eq_add_neg,neg_zero,add_zero]
  rw [z,signMax _ (le_of_lt p)] at t
  exact not_lt_of_ge (le_refl _) t

theorem stableRead (h : soundSequences) (x y : Sequences) :
    stored x = stored y → ∀ b t : Sequences, stored ((x + -b)*t) = stored ((y + -b)*t) := by
  intro e b t
  let f := fun a : Sequences => stored ((a + -b)*t)
  have eq : ∀ a c : Sequences, a ≈ c → f a = f c := by
    intro a c p
    exact h (CauSeq.mul_equiv_mul (CauSeq.add_equiv_add p (Setoid.refl _)) (Setoid.refl _))
  exact congrArg (Quot.lift f eq) e

theorem eventual (a b : Sequences) (k : Nat) (h : ∀ j, k ≤ j → a j = b j) : a ≈ b := by
  intro ε p
  refine ⟨k,fun j q => ?_⟩
  change |a j - b j| < ε
  rw [h j q, sub_self, IsAbsoluteValue.abv_zero abs]
  exact p

/-- A discrepancy at a late term forces an invertible gap on a tail.
    After translation and rescaling, an identification across this
    gap would identify the two constant sequences. -/
theorem equalityReadback (h : soundSequences) :
    readSequences ↔ directSeparation := by
  constructor
  · exact fun read e => discriminate (read e)
  intro sep a b e ε pos
  apply fixedGap abs (a-b) pos
  intro δ p k q
  let t : Sequences := ⟨_,reciprocalCauchy abs p (a:=a-b) q⟩
  have one : (a + -b)*t ≈ (1:Sequences) := by
    apply eventual _ _ k
    intro i ki
    have d : a i - b i ≠ 0 := aboveMin abs p (q i ki)
    change (a i + -b i)*(a i - b i)⁻¹ = (1:Rat)
    rw [← sub_eq_add_neg,Field.mul_inv_cancel _ d]
  have zero : (b + -b)*t ≈ (0:Sequences) := by
    apply eventual _ _ k
    intro i _
    change (b i + -b i)*t i = (0:Rat)
    rw [add_neg_cancel,zero_mul]
  exact sep ((h one).symm.trans ((stableRead h a b e b t).trans (h zero)))

theorem compatibilitySound (h : binaryCompatibility.{1,1,1}) : soundSequences :=
  fun {_ _} e => (binaryBoundary.mp h) e

theorem readbackResidual (h : binaryCompatibility.{1,1,1}) :
    residual ↔ readSequences :=
  (binaryResidual h).trans (directComplex.symm.trans
    (equalityReadback (compatibilitySound h)).symm)

end Concise.Front
