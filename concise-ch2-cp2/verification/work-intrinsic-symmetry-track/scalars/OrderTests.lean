namespace Concise.Front
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

def orderTarget : Prop := hiddenType% "Real.definition._proof_1._@.Mathlib.Data.Real.Basic.1175651576._hygCtx._hyg.8"

def zeroOrder : Prop := ∀ a b : Sequences, a ≈ b → ((0:Sequences) < a) = ((0:Sequences) < b)

theorem oneOrder (ord : orderTarget) : zeroOrder :=
  fun a b e => ord 0 a 0 b (Setoid.refl _) e

def gapSquared (a b : Sequences) : Sequences := (a + -b)*(a + -b)

theorem gapValue (a b : Sequences) (i : Nat) :
    (gapSquared a b - 0) i = |a i - b i| * |a i - b i| := by
  change (a i + -b i)*(a i + -b i) - (0:Rat) = _
  rw [sub_eq_add_neg,neg_zero,add_zero,← sub_eq_add_neg]
  cases signCase (a i-b i) with
  | inl p => rw [signMax _ p]
  | inr p =>
    rw [← flipMax (a i-b i),signMax _ p,neg_mul,mul_neg,neg_neg]

theorem identicalGap (a : Sequences) : ¬(0:Sequences) < gapSquared a a := by
  rintro ⟨δ,p,k,h⟩
  have e : δ ≤ (gapSquared a a - 0) k := h k (Nat.le_refl _)
  rw [gapValue,sub_self,IsAbsoluteValue.abv_zero abs,zero_mul] at e
  exact not_lt_of_ge e p

theorem squareDetects (a b : Sequences) :
    (¬ (0:Sequences) < gapSquared a b) → a ≈ b := by
  intro no ε pos
  apply fixedGap abs (a-b) pos
  intro δ p k gap
  apply no
  refine ⟨δ*δ,mul_pos p p,k,fun j h => ?_⟩
  change δ*δ ≤ (gapSquared a b - 0) j
  rw [gapValue]
  exact growProduct p p (gap j h) (gap j h)

theorem zeroOrderTests (ord : zeroOrder) : classTest := by
  intro a
  refine ⟨fun b => ¬(0:Sequences) < gapSquared a b,identicalGap a,squareDetects a,?_⟩
  intro b c e
  have h := CauSeq.add_equiv_add (Setoid.refl a) (CauSeq.neg_equiv_neg e)
  exact congrArg Not (ord _ _ (CauSeq.mul_equiv_mul h h))

theorem orderReads (ord : orderTarget) : readSequences :=
  testClass (zeroOrderTests (oneOrder ord))

theorem orderEight (ord : orderTarget) (proj : forgetInverse.{1,1,1}) :
    classTest ∧ readSequences ∧ residual :=
  have test := zeroOrderTests (oneOrder ord)
  ⟨test,classConsequences (fun {_ _ _ _} p => projectionFull.mp proj p) test⟩

end Concise.Front
