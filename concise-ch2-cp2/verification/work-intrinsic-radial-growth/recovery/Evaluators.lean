namespace Concise.Front
open NativeGeometryCore NativeIdealCore NativeUniquePairCore

/-- No identities on any of these functions are required. -/
structure Interpretation where
  minus : Complex → Complex
  plus : Complex → Complex → Complex
  times : Complex → Complex → Complex
  invert : Complex → Complex
  conjugate : Complex → Complex

noncomputable section
def interpret (o : Interpretation) (ρ : Nat → Complex) : Term → Complex
  | .var i => ρ i
  | .zero => 0
  | .one => 1
  | .neg a => o.minus (interpret o ρ a)
  | .add a b => o.plus (interpret o ρ a) (interpret o ρ b)
  | .mul a b => o.times (interpret o ρ a) (interpret o ρ b)
  | .inv a => o.invert (interpret o ρ a)
  | .conj a => o.conjugate (interpret o ρ a)

def sentence (o : Interpretation) (ρ : Nat → Complex) : Formula → Prop
  | .eq a b => interpret o ρ a = interpret o ρ b
  | .nonzero a => interpret o ρ a ≠ 0
  | .conj a b => sentence o ρ a ∧ sentence o ρ b
  | .imp a b => sentence o ρ a → sentence o ρ b
  | .all i f => ∀ c : Complex, sentence o (Function.update ρ i c) f

def rowTotal (o : Interpretation) (binders : List Nat) (ρ : Nat → Complex) (t : Term) :
    List (Nat → Complex) → Complex
  | [] => 0
  | σ :: rows => o.plus (interpret o (NativeFiniteSumSemantics.instantiate binders ρ σ) t)
    (rowTotal o binders ρ t rows)

def allEquations (o : Interpretation) (ρ : Nat → Complex) (es : List Equation) : Prop :=
  ∀ e ∈ es, interpret o ρ e.1 = interpret o ρ e.2

theorem splitAppend : oldType% List.mem_append := by
  intro A a l r
  induction l with
  | nil =>
    constructor
    · exact fun h => .inr h
    · rintro (h|h)
      · cases h
      exact h
  | cons x l ih =>
    constructor
    · intro h
      cases h with
      | head => exact .inl (.head _)
      | tail _ h =>
        cases ih.mp h with
        | inl t => exact .inl (.tail _ t)
        | inr t => exact .inr t
    · intro h
      cases h with
      | inl t => exact List.mem_append_left r t
      | inr t => exact List.mem_append_right _ t

theorem equationsEmpty (o : Interpretation) (ρ : Nat → Complex) : allEquations o ρ [] := by
  intro e h; cases h

theorem equationsCons (o : Interpretation) (ρ : Nat → Complex) (e : Equation) (es : List Equation) :
    allEquations o ρ (e::es) ↔ interpret o ρ e.1 = interpret o ρ e.2 ∧ allEquations o ρ es := by
  constructor
  · exact fun h => ⟨h _ (.head _),fun x p => h x (.tail _ p)⟩
  rintro ⟨a,b⟩ x hx
  cases hx with
  | head => exact a
  | tail _ h => exact b _ h

theorem equationsAppend (o : Interpretation) (ρ : Nat → Complex) (es fs : List Equation) :
    allEquations o ρ (es ++ fs) ↔ allEquations o ρ es ∧ allEquations o ρ fs := by
  constructor
  · exact fun h => ⟨fun e t => h e (List.mem_append_left _ t),fun e t => h e (List.mem_append_right _ t)⟩
  rintro ⟨a,b⟩ x hx
  cases splitAppend.mp hx with
  | inl p => exact a x p
  | inr p => exact b x p

theorem orFalse {a b : Bool} (h : (a||b)=false) : a=false ∧ b=false := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem unmentioned (o : Interpretation) (ρ : Nat → Complex) (i : Nat) (c : Complex)
    (t : Term) (h : occurs i t = false) :
    interpret o (Function.update ρ i c) t = interpret o ρ t := by
  induction t with
  | var j =>
    have q : j≠i := by
      intro e; subst j
      change decide (i=i) = false at h
      rw [decide_eq_true rfl] at h
      cases h
    change Function.update ρ i c j = ρ j
    unfold Function.update
    rw [dif_neg q]
  | zero => rfl
  | one => rfl
  | neg _ ih => exact congrArg o.minus (ih h)
  | inv _ ih => exact congrArg o.invert (ih h)
  | conj _ ih => exact congrArg o.conjugate (ih h)
  | add a b x y => exact congrArg₂ o.plus (x (orFalse h).1) (y (orFalse h).2)
  | mul a b x y => exact congrArg₂ o.times (x (orFalse h).1) (y (orFalse h).2)

theorem pairFree (o : Interpretation) (ρ : Nat → Complex) (i j : Nat) (z : Complex × Complex)
    (t : Term) (a : occurs i t = false) (b : occurs j t = false) :
    interpret o (NativeUniquePairSemantics.assignPair ρ i j z) t = interpret o ρ t :=
  (unmentioned o _ j z.2 t b).trans (unmentioned o ρ i z.1 t a)

theorem rowsAgree (o : Interpretation) (bs : List Nat) (ρ : Nat → Complex) (a b : Term)
    (h : ∀ σ, interpret o (NativeFiniteSumSemantics.instantiate bs ρ σ) a =
      interpret o (NativeFiniteSumSemantics.instantiate bs ρ σ) b) (rows : List (Nat → Complex)) :
    rowTotal o bs ρ a rows = rowTotal o bs ρ b rows := by
  induction rows with
  | nil => rfl
  | cons σ _ ih => exact congrArg₂ o.plus (h σ) ih

end
end Concise.Front
