namespace Concise.Front
open NativeGeometryCore NativeIdealCore NativeUniquePairCore

theorem instantiateFree (o : Interpretation) (bs : List Nat) (ρ σ : Nat → Complex)
    (t : Term) (h : ∀ i ∈ bs, occurs i t = false) :
    interpret o (NativeFiniteSumSemantics.instantiate bs ρ σ) t = interpret o ρ t := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons i _ ih =>
    exact (ih (Function.update ρ i (σ i)) (fun j e => h j (.tail _ e))).trans
      (unmentioned o ρ i (σ i) t (h i (.head _)))

theorem replacePair (o : Interpretation) (ρ : Nat → Complex) (i j : Nat) (l r t : Term)
    (h : i ≠ j) :
    interpret o ρ (substitute i j l r t) =
      interpret o (NativeUniquePairSemantics.assignPair ρ i j (interpret o ρ l,interpret o ρ r)) t := by
  induction t with
  | var k =>
    change interpret o ρ (if k=i then l else if k=j then r else Term.var k) =
      Function.update (Function.update ρ i (interpret o ρ l)) j (interpret o ρ r) k
    by_cases x : k=i
    · subst k
      rw [if_pos rfl]
      unfold Function.update
      rw [dif_neg h,dif_pos rfl]
    rw [if_neg x]
    by_cases y : k=j
    · subst k
      rw [if_pos rfl]
      unfold Function.update
      rw [dif_pos rfl]
    rw [if_neg y]
    unfold Function.update
    rw [dif_neg y,dif_neg x]
    rfl
  | zero => rfl
  | one => rfl
  | neg _ ih => exact congrArg o.minus ih
  | inv _ ih => exact congrArg o.invert ih
  | conj _ ih => exact congrArg o.conjugate ih
  | add _ _ x y => exact congrArg₂ o.plus x y
  | mul _ _ x y => exact congrArg₂ o.times x y

theorem termNeg (o : Interpretation) (ρ : Nat → Complex) (a : Term) :
    interpret o ρ (.neg a) = o.minus (interpret o ρ a) := rfl

theorem termAdd (o : Interpretation) (ρ : Nat → Complex) (a b : Term) :
    interpret o ρ (.add a b) = o.plus (interpret o ρ a) (interpret o ρ b) := rfl

theorem termMul (o : Interpretation) (ρ : Nat → Complex) (a b : Term) :
    interpret o ρ (.mul a b) = o.times (interpret o ρ a) (interpret o ρ b) := rfl

theorem termInv (o : Interpretation) (ρ : Nat → Complex) (a : Term) :
    interpret o ρ (.inv a) = o.invert (interpret o ρ a) := rfl

theorem termConj (o : Interpretation) (ρ : Nat → Complex) (a : Term) :
    interpret o ρ (.conj a) = o.conjugate (interpret o ρ a) := rfl

theorem formulaEq (o : Interpretation) (ρ : Nat → Complex) (a b : Term) :
    sentence o ρ (.eq a b) = (interpret o ρ a = interpret o ρ b) := rfl

theorem formulaNe (o : Interpretation) (ρ : Nat → Complex) (a : Term) :
    sentence o ρ (.nonzero a) = (interpret o ρ a ≠ 0) := rfl

theorem formulaAnd (o : Interpretation) (ρ : Nat → Complex) (a b : Formula) :
    sentence o ρ (.conj a b) = (sentence o ρ a ∧ sentence o ρ b) := rfl

theorem formulaImp (o : Interpretation) (ρ : Nat → Complex) (a b : Formula) :
    sentence o ρ (.imp a b) = (sentence o ρ a → sentence o ρ b) := rfl

theorem formulaAll (o : Interpretation) (ρ : Nat → Complex) (i : Nat) (a : Formula) :
    sentence o ρ (.all i a) = (∀ z : Complex, sentence o (Function.update ρ i z) a) := rfl

theorem rowStep (o : Interpretation) (bs : List Nat) (ρ : Nat → Complex) (t : Term)
    (σ : Nat → Complex) (rows : List (Nat → Complex)) :
    rowTotal o bs ρ t (σ::rows) = o.plus
      (interpret o (NativeFiniteSumSemantics.instantiate bs ρ σ) t) (rowTotal o bs ρ t rows) := rfl

theorem arbitraryEquations (o : Interpretation) (ρ : Nat → Complex) (es : List Equation) :
    allEquations o ρ es = (∀ e ∈ es, interpret o ρ e.1 = interpret o ρ e.2) := rfl

end Concise.Front
