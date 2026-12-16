import ReturnProdLine

/-! A direct implementation of the two constructive-scope statements.
The antecedents include the growing-history condition and radial uniqueness.
The syntax, semantics and checker below are source slices.
See provenance.json for their locations. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option linter.unusedVariables false
theorem congrArg₂ {α β γ : Sort _} (f : α → β → γ) {a b : α} {c d : β} (h : a=b) (k : c=d) : f a c = f b d := by
  cases h
  cases k
  rfl
namespace Function
universe u v
variable {α : Sort u} {β : α → Sort v} [DecidableEq α]
def update (f : ∀ a, β a) (a' : α) (v : β a') (a : α) : β a :=
  if h : a = a' then Eq.ndrec v h.symm else f a
theorem update_self (a : α) (v : β a) (f : ∀ a, β a) : update f a v a = v := dif_pos rfl
theorem update_of_ne {a a' : α} (h : a ≠ a') (v : β a') (f : ∀ a, β a) : update f a' v a = f a := dif_neg h
end Function
namespace Drk.Logicality.NativeArithmetic
-- Source v2/Drk/Papers/Logicality/NativeArithmetic.lean 107-130
inductive ATerm where
  | lit (n : Nat)
  | ref (i : Nat)
  | plus (a b : ATerm)
  | times (a b : ATerm)
  deriving DecidableEq, Repr

abbrev Equation := ATerm × ATerm

/-- Executable evaluation of closed numerical expressions only. -/
def closedValue : ATerm → Option Nat
  | .lit n => some n
  | .ref _ => none
  | .plus a b => do return (← closedValue a) + (← closedValue b)
  | .times a b => do return (← closedValue a) * (← closedValue b)

def substituteA (i : Nat) (a : ATerm) : ATerm → ATerm
  | .lit n => .lit n
  | .ref j => if j = i then a else .ref j
  | .plus b c => .plus (substituteA i a b) (substituteA i a c)
  | .times b c => .times (substituteA i a b) (substituteA i a c)

def substituteEquation (i : Nat) (a : ATerm) (e : Equation) : Equation :=
  (substituteA i a e.1, substituteA i a e.2)
-- Source v2/Drk/Papers/Logicality/NativeExecution.lean 20-24
def evalNumber (ρ : Nat → Nat) : ATerm → Nat
  | .lit n => n
  | .ref i => ρ i
  | .plus a b => evalNumber ρ a + evalNumber ρ b
  | .times a b => evalNumber ρ a * evalNumber ρ b
-- Source v2/Drk/Papers/Logicality/NativeQuantifiers.lean 45-59
inductive NFormula where
  | equal (a b : ATerm)
  | conj (a b : NFormula)
  | disj (a b : NFormula)
  | neg (a : NFormula)
  | existsReg (i : Nat) (body : NFormula)
  deriving DecidableEq, Repr

/-- Numerical specification used to prove the implementation correspondence. -/
def numberFormula (ρ : Nat → Nat) : NFormula → Prop
  | .equal a b => evalNumber ρ a = evalNumber ρ b
  | .conj a b => numberFormula ρ a ∧ numberFormula ρ b
  | .disj a b => numberFormula ρ a ∨ numberFormula ρ b
  | .neg a => ¬ numberFormula ρ a
  | .existsReg i body => ∃ n, numberFormula (Function.update ρ i n) body
-- Source v2/Drk/Papers/Logicality/ArithmeticProofChecking.lean 33-42
inductive AProof where
  | refl (a : ATerm)
  | closed (e : Equation)
  | symm (p : AProof)
  | trans (p q : AProof)
  | plus (p q : AProof)
  | times (p q : AProof)
  | inst (i : Nat) (a : ATerm) (p : AProof)
  | addComm (a b : ATerm)
  deriving DecidableEq, Repr
-- Source v2/Drk/Papers/Logicality/QuantifiedProofChecking.lean 17-23
def substituteNFormula (i n : Nat) : NFormula → NFormula
  | .equal a b => .equal (substituteA i (.lit n) a) (substituteA i (.lit n) b)
  | .conj a b => .conj (substituteNFormula i n a) (substituteNFormula i n b)
  | .disj a b => .disj (substituteNFormula i n a) (substituteNFormula i n b)
  | .neg a => .neg (substituteNFormula i n a)
  | .existsReg j body =>
      if j = i then .existsReg j body else .existsReg j (substituteNFormula i n body)
-- Source v2/Drk/Papers/Logicality/QuantifiedProofChecking.lean 90-98
inductive NProof where
  | eq (p : AProof)
  | neqClosed (a b : ATerm)
  | conj (p q : NProof)
  | disjLeft (p : NProof) (ψ : NFormula)
  | disjRight (φ : NFormula) (q : NProof)
  | existsIntro (i n : Nat) (body : NFormula) (p : NProof)
  | allIntro (i : Nat) (p : NProof)
  deriving DecidableEq, Repr
-- Source v2/Drk/Papers/Logicality/BoundedProofChecking.lean 13-18
def lessAt (k : Nat) (a b : ATerm) : NFormula :=
  .existsReg k (.equal (.plus (.plus a (.ref k)) (.lit 1)) b)

/-- The exact bounded-universal syntax used by the existing trace formulas. -/
def boundedAt (i k : Nat) (bound : ATerm) (row : NFormula) : NFormula :=
  .neg (.existsReg i (.conj (.neg (lessAt k bound (.ref i))) (.neg row)))
-- Source v2/Drk/Papers/Logicality/BoundedProofChecking.lean 44-52
inductive TraceProof where
  | base (p : NProof)
  | closedNotLess (k : Nat) (a b : ATerm)
  | conj (p q : TraceProof)
  | disjLeft (p : TraceProof) (ψ : NFormula)
  | disjRight (φ : NFormula) (q : TraceProof)
  | existsIntro (i n : Nat) (body : NFormula) (p : TraceProof)
  | bounded (i k : Nat) (bound : ATerm) (row : NFormula) (children : List TraceProof)
  deriving Repr
end Drk.Logicality.NativeArithmetic
-- Source Concise/OptionLeafCore.lean 6-18
namespace Concise.OptionLeafCore

def checkPair (test : Nat → Nat → Bool) (x y : Option Nat) : Bool :=
  match x with
  | none => false
  | some m =>
    match y with
    | none => false
    | some n => test m n

def checkEq (x y : Option Nat) : Bool := checkPair (fun m n => m == n) x y

def checkNe (x y : Option Nat) : Bool := checkPair (fun m n => decide (m ≠ n)) x y
end Concise.OptionLeafCore
-- Source Concise/ConstructiveTreeChecker.lean 8-50
namespace Concise.ConstructiveTreeChecker
open Drk.Logicality.NativeArithmetic

def checkClosedConstructive (e : Equation) : Bool :=
  Concise.OptionLeafCore.checkEq (closedValue e.1) (closedValue e.2)

def checkClosedNeConstructive (a b : ATerm) : Bool :=
  Concise.OptionLeafCore.checkNe (closedValue a) (closedValue b)

def inferAProofConstructive : AProof → Option Equation
  | .refl a => some (a, a)
  | .closed e => if checkClosedConstructive e then some e else none
  | .symm p => do
    let e ← inferAProofConstructive p
    return (e.2, e.1)
  | .trans p q => do
    let e ← inferAProofConstructive p
    let f ← inferAProofConstructive q
    if e.2 = f.1 then some (e.1, f.2) else none
  | .plus p q => do
    let e ← inferAProofConstructive p
    let f ← inferAProofConstructive q
    return (.plus e.1 f.1, .plus e.2 f.2)
  | .times p q => do
    let e ← inferAProofConstructive p
    let f ← inferAProofConstructive q
    return (.times e.1 f.1, .times e.2 f.2)
  | .inst i a p => do
    let e ← inferAProofConstructive p
    return substituteEquation i a e
  | .addComm a b => some (.plus a b, .plus b a)

def inferNProofConstructive : NProof → Option NFormula
  | .eq p => do let e ← inferAProofConstructive p; return .equal e.1 e.2
  | .neqClosed a b => if checkClosedNeConstructive a b then some (.neg (.equal a b)) else none
  | .conj p q => do return .conj (← inferNProofConstructive p) (← inferNProofConstructive q)
  | .disjLeft p ψ => do return .disj (← inferNProofConstructive p) ψ
  | .disjRight φ q => do return .disj φ (← inferNProofConstructive q)
  | .existsIntro i n body p => do
      let φ ← inferNProofConstructive p
      if φ = substituteNFormula i n body then some (.existsReg i body) else none
  | .allIntro i p => do return .neg (.existsReg i (.neg (← inferNProofConstructive p)))

end Concise.ConstructiveTreeChecker
-- Source Concise/ConstructiveTraceChecker.lean 8-61
namespace Concise.ConstructiveTraceChecker
open Drk.Logicality.NativeArithmetic Concise.ConstructiveTreeChecker

private def closedCase (k : Nat) (a b : ATerm) : Option NFormula := do
  let m ← closedValue a
  let n ← closedValue b
  if n ≤ m then some (.neg (lessAt k a b)) else none

mutual
  def infer : TraceProof → Option NFormula
    | .base p => inferNProofConstructive p
    | .closedNotLess k a b => closedCase k a b
    | .conj p q => do return .conj (← infer p) (← infer q)
    | .disjLeft p ψ => do return .disj (← infer p) ψ
    | .disjRight φ q => do return .disj φ (← infer q)
    | .existsIntro i n body p => do
        let φ ← infer p
        if φ = substituteNFormula i n body then some (.existsReg i body) else none
    | .bounded i k bound row children => do
        let B ← closedValue bound
        if k ≠ i ∧ children.length = B + 1 ∧ checkChildren i row 0 children = true
        then some (boundedAt i k bound row) else none
  termination_by structural p => p

  def checkChildren (i : Nat) (row : NFormula) (start : Nat) : List TraceProof → Bool
    | [] => true
    | p :: ps => decide (infer p = some (substituteNFormula i start row)) &&
        checkChildren i row (start + 1) ps
  termination_by structural ps => ps
end

theorem infer_base (p : NProof) : infer (.base p) = inferNProofConstructive p := rfl
theorem infer_closed (k : Nat) (a b : ATerm) : infer (.closedNotLess k a b) = closedCase k a b := rfl
theorem infer_conj (p q : TraceProof) :
    infer (.conj p q) = (do return .conj (← infer p) (← infer q)) := rfl
theorem infer_left (p : TraceProof) (ψ : NFormula) :
    infer (.disjLeft p ψ) = (do return .disj (← infer p) ψ) := rfl
theorem infer_right (φ : NFormula) (q : TraceProof) :
    infer (.disjRight φ q) = (do return .disj φ (← infer q)) := rfl
theorem infer_exists (i n : Nat) (body : NFormula) (p : TraceProof) :
    infer (.existsIntro i n body p) = (do
      let φ ← infer p
      if φ = substituteNFormula i n body then some (.existsReg i body) else none) := rfl
theorem infer_bounded (i k : Nat) (bound : ATerm) (row : NFormula) (ps : List TraceProof) :
    infer (.bounded i k bound row ps) = (do
      let B ← closedValue bound
      if k ≠ i ∧ ps.length = B + 1 ∧ checkChildren i row 0 ps = true
      then some (boundedAt i k bound row) else none) := rfl
theorem children_nil (i : Nat) (row : NFormula) (start : Nat) :
    checkChildren i row start [] = true := rfl
theorem children_cons (i : Nat) (row : NFormula) (start : Nat) (p : TraceProof) (ps : List TraceProof) :
    checkChildren i row start (p :: ps) =
      (decide (infer p = some (substituteNFormula i start row)) &&
        checkChildren i row (start + 1) ps) := rfl
end Concise.ConstructiveTraceChecker
-- Source Concise/ConstructiveScope.lean 7-133
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic

/-- Remove all occurrences, preserving the order of every remaining occurrence. -/
def removeRegister (i : Nat) : List Nat → List Nat
  | [] => []
  | j :: js => if j = i then removeRegister i js else j :: removeRegister i js

def member (i : Nat) : List Nat → Bool
  | [] => false
  | j :: js => decide (i = j) || member i js

def termRegisters : ATerm → List Nat
  | .lit _ => []
  | .ref i => [i]
  | .plus a b => termRegisters a ++ termRegisters b
  | .times a b => termRegisters a ++ termRegisters b

def formulaRegisters : NFormula → List Nat
  | .equal a b => termRegisters a ++ termRegisters b
  | .conj a b => formulaRegisters a ++ formulaRegisters b
  | .disj a b => formulaRegisters a ++ formulaRegisters b
  | .neg a => formulaRegisters a
  | .existsReg i body => removeRegister i (formulaRegisters body)

def termClosed (a : ATerm) : Bool := (termRegisters a).isEmpty

def formulaClosed (φ : NFormula) : Bool := (formulaRegisters φ).isEmpty

set_option backward.match.sparseCases false in
/-- Literal original trace shapes and capture guards. No truth test is added.
Eager constructor splitting avoids sparse-case helper bitwise implementation. -/
def traceSupported : NFormula → Bool
  | .equal _ _ => true
  | .conj a b => traceSupported a && traceSupported b
  | .disj a b => traceSupported a && traceSupported b
  | .existsReg _ body => traceSupported body
  | .neg (.equal _ _) => true
  | .neg (.existsReg i (.conj
      (.neg (.existsReg k (.equal (.plus (.plus bound (.ref r)) (.lit 1)) (.ref s))))
      (.neg row))) =>
      decide (r = k) && decide (s = i) && decide (k ≠ i) &&
        !(member i (termRegisters bound)) && !(member k (termRegisters bound)) &&
        traceSupported row
  | .neg (.existsReg k (.equal (.plus (.plus a (.ref r)) (.lit 1)) b)) =>
      decide (r = k) && !(member k (termRegisters a)) && !(member k (termRegisters b))
  | _ => false
termination_by structural φ => φ

theorem or_true_iff (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem mem_cons_iff (i j : Nat) (xs : List Nat) : i ∈ j :: xs ↔ i = j ∨ i ∈ xs := by
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ h => exact Or.inr h
  · intro h
    cases h with
    | inl h => cases h; exact .head _
    | inr h => exact .tail _ h

theorem member_iff (i : Nat) (xs : List Nat) : member i xs = true ↔ i ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (List.not_mem_nil h)⟩
  | cons j js ih =>
    constructor
    · intro h
      cases (or_true_iff _ _).mp h with
      | inl he => exact (mem_cons_iff _ _ _).mpr (Or.inl (of_decide_eq_true he))
      | inr hm => exact (mem_cons_iff _ _ _).mpr (Or.inr (ih.mp hm))
    · intro h
      cases (mem_cons_iff _ _ _).mp h with
      | inl he => exact (or_true_iff _ _).mpr (Or.inl (decide_eq_true he))
      | inr hm => exact (or_true_iff _ _).mpr (Or.inr (ih.mpr hm))

theorem not_member_iff (i : Nat) (xs : List Nat) : member i xs = false ↔ i ∉ xs := by
  constructor
  · intro h hm
    have ht := (member_iff i xs).mpr hm
    exact Bool.noConfusion (h.symm.trans ht)
  · intro h
    cases e : member i xs with
    | false => rfl
    | true => exact False.elim (h ((member_iff i xs).mp e))

theorem mem_removeRegister (i j : Nat) (xs : List Nat) :
    j ∈ removeRegister i xs ↔ j ≠ i ∧ j ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => False.elim (List.not_mem_nil h),
      fun h => False.elim (List.not_mem_nil h.2)⟩
  | cons k ks ih =>
    by_cases hki : k = i
    · rw [removeRegister, if_pos hki]
      constructor
      · intro h
        exact ⟨(ih.mp h).1, (mem_cons_iff _ _ _).mpr (Or.inr (ih.mp h).2)⟩
      · intro h
        cases (mem_cons_iff _ _ _).mp h.2 with
        | inl hjk => exact False.elim (h.1 (hjk.trans hki))
        | inr hm => exact ih.mpr ⟨h.1, hm⟩
    · rw [removeRegister, if_neg hki]
      constructor
      · intro h
        cases (mem_cons_iff _ _ _).mp h with
        | inl hjk => exact ⟨fun hji => hki (hjk.symm.trans hji), (mem_cons_iff _ _ _).mpr (Or.inl hjk)⟩
        | inr hm => exact ⟨(ih.mp hm).1, (mem_cons_iff _ _ _).mpr (Or.inr (ih.mp hm).2)⟩
      · intro h
        cases (mem_cons_iff _ _ _).mp h.2 with
        | inl hjk => exact (mem_cons_iff _ _ _).mpr (Or.inl hjk)
        | inr hm => exact (mem_cons_iff _ _ _).mpr (Or.inr (ih.mpr ⟨h.1, hm⟩))

theorem isEmpty_iff (xs : List Nat) : xs.isEmpty = true ↔ ∀ i, i ∉ xs := by
  cases xs with
  | nil => exact ⟨fun _ _ h => List.not_mem_nil h, fun _ => rfl⟩
  | cons j js =>
    exact ⟨fun h => False.elim (Bool.noConfusion h),
      fun h => False.elim (h j ((mem_cons_iff _ _ _).mpr (Or.inl rfl)))⟩

theorem termClosed_iff (a : ATerm) : termClosed a = true ↔ ∀ i, i ∉ termRegisters a :=
  isEmpty_iff _

theorem formulaClosed_iff (φ : NFormula) : formulaClosed φ = true ↔ ∀ i, i ∉ formulaRegisters φ :=
  isEmpty_iff _

end Concise.ConstructiveScope
-- Source Concise/ConstructiveSoundness.lean 8-16
namespace Concise.ConstructiveSoundness
open Drk.Logicality.NativeArithmetic Concise.ConstructiveTreeChecker

theorem bind_some {α β : Type} (x : Option α) (f : α → Option β) (b : β)
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

-- Source Concise/ConstructiveSoundness.lean 23-30
theorem and_true (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

-- Source Concise/ConstructiveSoundness.lean 41-70
theorem eval_closed (ρ : Nat → Nat) (a : ATerm) (n : Nat)
    (h : closedValue a = some n) : evalNumber ρ a = n := by
  induction a generalizing n with
  | lit m => exact Option.some.inj h
  | ref i => cases h
  | plus a b ha hb =>
    obtain ⟨m, hm, hrest⟩ := bind_some _ _ _ h
    obtain ⟨k, hk, hout⟩ := bind_some _ _ _ hrest
    exact (congrArg₂ Nat.add (ha m hm) (hb k hk)).trans (Option.some.inj hout)
  | times a b ha hb =>
    obtain ⟨m, hm, hrest⟩ := bind_some _ _ _ h
    obtain ⟨k, hk, hout⟩ := bind_some _ _ _ hrest
    exact (congrArg₂ Nat.mul (ha m hm) (hb k hk)).trans (Option.some.inj hout)

theorem eval_substitution (ρ : Nat → Nat) (i : Nat) (a b : ATerm) :
    evalNumber ρ (substituteA i a b) = evalNumber (Function.update ρ i (evalNumber ρ a)) b := by
  induction b with
  | lit n => rfl
  | ref j =>
    by_cases h : j = i
    · subst j
      change evalNumber ρ (if i = i then a else ATerm.ref i) = _
      rw [if_pos rfl]
      exact (Function.update_self i (evalNumber ρ a) ρ).symm
    · change evalNumber ρ (if j = i then a else ATerm.ref j) = _
      rw [if_neg h]
      exact (Function.update_of_ne h (evalNumber ρ a) ρ).symm
  | plus b c hb hc => exact congrArg₂ Nat.add hb hc
  | times b c hb hc => exact congrArg₂ Nat.mul hb hc

-- Source Concise/ConstructiveSoundness.lean 113-181
theorem eval_congr (ρ σ : Nat → Nat) (h : ∀ i, ρ i = σ i) (a : ATerm) :
    evalNumber ρ a = evalNumber σ a := by
  induction a with
  | lit n => rfl
  | ref i => exact h i
  | plus a b ha hb => exact congrArg₂ Nat.add ha hb
  | times a b ha hb => exact congrArg₂ Nat.mul ha hb

theorem formula_congr (ρ σ : Nat → Nat) (h : ∀ i, ρ i = σ i) (φ : NFormula) :
    numberFormula ρ φ ↔ numberFormula σ φ := by
  induction φ generalizing ρ σ with
  | equal a b =>
    exact ⟨fun he => (eval_congr ρ σ h a).symm.trans (he.trans (eval_congr ρ σ h b)),
      fun he => (eval_congr ρ σ h a).trans (he.trans (eval_congr ρ σ h b).symm)⟩
  | conj a b ha hb => exact and_congr (ha ρ σ h) (hb ρ σ h)
  | disj a b ha hb => exact or_congr (ha ρ σ h) (hb ρ σ h)
  | neg a ha => exact not_congr (ha ρ σ h)
  | existsReg i body ih =>
    apply exists_congr
    intro n
    apply ih
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    · exact (Function.update_of_ne hj n ρ).trans
        ((h j).trans (Function.update_of_ne hj n σ).symm)

theorem formula_substitution (ρ : Nat → Nat) (i n : Nat) (φ : NFormula) :
    numberFormula ρ (substituteNFormula i n φ) ↔ numberFormula (Function.update ρ i n) φ := by
  induction φ generalizing ρ with
  | equal a b =>
    exact ⟨fun he => (eval_substitution ρ i (.lit n) a).symm.trans
      (he.trans (eval_substitution ρ i (.lit n) b)),
      fun he => (eval_substitution ρ i (.lit n) a).trans
        (he.trans (eval_substitution ρ i (.lit n) b).symm)⟩
  | conj a b ha hb => exact and_congr (ha ρ) (hb ρ)
  | disj a b ha hb => exact or_congr (ha ρ) (hb ρ)
  | neg a ha => exact not_congr (ha ρ)
  | existsReg j body ih =>
    by_cases hji : j = i
    · subst j
      change numberFormula ρ (if i = i then .existsReg i body else
        .existsReg i (substituteNFormula i n body)) ↔ _
      rw [if_pos rfl]
      apply exists_congr
      intro m
      apply formula_congr
      intro k
      by_cases hk : k = i
      · subst k
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, Function.update_of_ne hk]
    · change numberFormula ρ (if j = i then .existsReg j body else
        .existsReg j (substituteNFormula i n body)) ↔ _
      rw [if_neg hji]
      apply exists_congr
      intro m
      refine (ih _).trans (formula_congr _ _ ?_ body)
      intro k
      by_cases hki : k = i
      · subst k
        rw [Function.update_self, Function.update_of_ne (Ne.symm hji), Function.update_self]
      · by_cases hkj : k = j
        · subst k
          rw [Function.update_of_ne hji, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hki, Function.update_of_ne hkj,
            Function.update_of_ne hkj, Function.update_of_ne hki]

-- Source Concise/ConstructiveSoundness.lean 230-235
theorem le_add_witness {m n : Nat} (h : m ≤ n) : ∃ k, n = m + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step h ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ hk⟩
end Concise.ConstructiveSoundness
-- Source Concise/ConstructiveScopeCompleteness.lean 8-23
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTreeChecker

inductive Supported : NFormula → Prop where
  | equal (a b : ATerm) : Supported (.equal a b)
  | notEqual (a b : ATerm) : Supported (.neg (.equal a b))
  | notLess (k : Nat) (a b : ATerm)
      (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b) :
      Supported (.neg (lessAt k a b))
  | conj {a b : NFormula} : Supported a → Supported b → Supported (.conj a b)
  | disj {a b : NFormula} : Supported a → Supported b → Supported (.disj a b)
  | existsReg (i : Nat) {body : NFormula} : Supported body → Supported (.existsReg i body)
  | bounded (i k : Nat) (bound : ATerm) {row : NFormula}
      (hik : k ≠ i) (hi : i ∉ termRegisters bound) (hk : k ∉ termRegisters bound) :
      Supported row → Supported (boundedAt i k bound row)
-- Source Concise/ConstructiveScopeCompleteness.lean 254-259
def formulaNodes : NFormula → Nat
  | .equal _ _ => 1
  | .conj a b => formulaNodes a + formulaNodes b + 1
  | .disj a b => formulaNodes a + formulaNodes b + 1
  | .neg a => formulaNodes a + 1
  | .existsReg _ a => formulaNodes a + 1
-- Source Concise/ConstructiveScopeCompleteness.lean 280-315
theorem infer_closed_of_values (k : Nat) (a b : ATerm) (m n : Nat)
    (ha : closedValue a = some m) (hb : closedValue b = some n) (hle : n ≤ m) :
    ConstructiveTraceChecker.infer (.closedNotLess k a b) = some (.neg (lessAt k a b)) := by
  change (do
    let m ← closedValue a
    let n ← closedValue b
    if n ≤ m then some (NFormula.neg (lessAt k a b)) else none) = _
  rw [ha, hb]
  exact if_pos hle

/-- Finite witnesses are assembled by induction, for arbitrary starting index.
No choice of an infinite family of proof trees is required. -/
theorem children_from_derivations (i : Nat) (row : NFormula) (start count : Nat)
    (h : ∀ j, j < count → ∃ p : TraceProof,
      ConstructiveTraceChecker.infer p = some (substituteNFormula i (start+j) row)) :
    ∃ ps : List TraceProof, ps.length = count ∧
      ConstructiveTraceChecker.checkChildren i row start ps = true := by
  induction count generalizing start with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ count ih =>
    obtain ⟨p, hp⟩ := h 0 (Nat.zero_lt_succ count)
    have tail : ∀ j, j < count → ∃ p : TraceProof,
        ConstructiveTraceChecker.infer p = some (substituteNFormula i ((start+1)+j) row) := by
      intro j hj
      obtain ⟨q, hq⟩ := h (j+1) (Nat.succ_lt_succ hj)
      have e : start+(j+1) = (start+1)+j :=
        (congrArg (fun n => start+n) (Nat.add_comm j 1)).trans (Nat.add_assoc start 1 j).symm
      exact ⟨q, e ▸ hq⟩
    obtain ⟨ps, hlen, hps⟩ := ih (start+1) tail
    refine ⟨p::ps, congrArg Nat.succ hlen, ?_⟩
    have hp' : ConstructiveTraceChecker.infer p = some (substituteNFormula i start row) := hp
    have hd : decide (ConstructiveTraceChecker.infer p = some (substituteNFormula i start row)) = true :=
      decide_eq_true hp'
    change (decide (ConstructiveTraceChecker.infer p = some (substituteNFormula i start row)) &&
      ConstructiveTraceChecker.checkChildren i row (start+1) ps) = true
    exact (congrArg (fun v => v && ConstructiveTraceChecker.checkChildren i row (start+1) ps) hd).trans hps
end Concise.ConstructiveScope
-- Source work-intrinsic-motion-frame/replace/Scope.lean 7-508
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic
open ConstructiveTreeChecker

theorem scClean_nil {xs ys : List Nat} (h : xs ++ ys = []) : xs = [] ∧ ys = [] := by
  cases xs with
  | nil => exact ⟨rfl,h⟩
  | cons j js =>
    change j :: (js ++ ys) = [] at h
    cases h

theorem scClean_take {i j : Nat} (xs : List Nat) (h : j ≠ i) :
    removeRegister i (j :: xs) = j :: removeRegister i xs :=
  if_neg h

theorem scClean_drop (i : Nat) (xs : List Nat) :
    removeRegister i (i :: xs) = removeRegister i xs :=
  if_pos rfl

theorem remove_append_clean (i : Nat) (xs ys : List Nat) :
    removeRegister i (xs ++ ys) = removeRegister i xs ++ removeRegister i ys := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    change removeRegister i (j :: (js ++ ys)) = _
    by_cases h : j = i
    · subst j
      rw [scClean_drop,scClean_drop,ih]
    rw [scClean_take _ h,scClean_take _ h,ih]
    rfl

theorem remove_absent_clean (i : Nat) (xs : List Nat) (h : i ∉ xs) :
    removeRegister i xs = xs := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    have hji : j ≠ i := fun e => h ((mem_cons_iff _ _ _).2 (.inl e.symm))
    have hj : i ∉ js := fun hi => h ((mem_cons_iff _ _ _).2 (.inr hi))
    rw [scClean_take _ hji,ih hj]

theorem remove_idempotent_clean (i : Nat) (xs : List Nat) :
    removeRegister i (removeRegister i xs) = removeRegister i xs :=
  remove_absent_clean _ _ (fun h => ((mem_removeRegister _ _ _).mp h).1 rfl)

theorem remove_commute_clean (i j : Nat) (xs : List Nat) :
    removeRegister i (removeRegister j xs) = removeRegister j (removeRegister i xs) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    by_cases ki : k = i
    · subst k
      by_cases ij : i = j
      · subst j
        rfl
      rw [scClean_take _ ij,scClean_drop,scClean_drop,ih]
    by_cases kj : k = j
    · subst k
      rw [scClean_drop,scClean_take _ ki,scClean_drop,ih]
    rw [scClean_take _ kj,scClean_take _ ki,scClean_take _ ki,scClean_take _ kj,ih]

theorem scClean_ref (i n j : Nat) :
    substituteA i (.lit n) (.ref j) = if j = i then .lit n else .ref j := rfl

theorem scClean_bind (i n j : Nat) (body : NFormula) :
    substituteNFormula i n (.existsReg j body) =
    (if j = i then .existsReg j body else .existsReg j (substituteNFormula i n body)) := rfl

theorem termRegisters_substitute_clean (i n : Nat) (a : ATerm) :
    termRegisters (substituteA i (.lit n) a) = removeRegister i (termRegisters a) := by
  induction a with
  | lit m => rfl
  | ref j =>
    change _ = removeRegister i [j]
    rw [scClean_ref]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl,scClean_drop]
      rfl
    rw [if_neg h,scClean_take _ h]
    rfl
  | plus a b ha hb | times a b ha hb =>
    exact (congrArg₂ (fun a b : List Nat => a ++ b) ha hb).trans
      (remove_append_clean i (termRegisters a) (termRegisters b)).symm

theorem formulaRegisters_substitute_clean (i n : Nat) (φ : NFormula) :
    formulaRegisters (substituteNFormula i n φ) = removeRegister i (formulaRegisters φ) := by
  induction φ with
  | equal a b =>
    exact (congrArg₂ (fun a b : List Nat => a ++ b)
      (termRegisters_substitute_clean i n a) (termRegisters_substitute_clean i n b)).trans
        (remove_append_clean i (termRegisters a) (termRegisters b)).symm
  | conj a b ha hb | disj a b ha hb =>
    exact (congrArg₂ (fun a b : List Nat => a ++ b) ha hb).trans
      (remove_append_clean i (formulaRegisters a) (formulaRegisters b)).symm
  | neg a ha => exact ha
  | existsReg j body ih =>
    rw [scClean_bind]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl]
      exact (remove_idempotent_clean i (formulaRegisters body)).symm
    rw [if_neg h]
    exact (congrArg (removeRegister j) ih).trans
      (remove_commute_clean j i (formulaRegisters body))

theorem substituteA_of_not_mem_clean (i n : Nat) (a : ATerm)
    (hi : i ∉ termRegisters a) : substituteA i (.lit n) a = a := by
  induction a with
  | lit m => rfl
  | ref j =>
    have h : j ≠ i := fun e => hi (e ▸ List.Mem.head [])
    rw [scClean_ref,if_neg h]
  | plus a b ha hb =>
    exact congrArg₂ ATerm.plus
      (ha fun x => hi (List.mem_append_left (termRegisters b) x))
      (hb fun x => hi (List.mem_append_right (termRegisters a) x))
  | times a b ha hb =>
    exact congrArg₂ ATerm.times
      (ha fun x => hi (List.mem_append_left (termRegisters b) x))
      (hb fun x => hi (List.mem_append_right (termRegisters a) x))

theorem formulaNodes_substitute_clean (i n : Nat) (φ : NFormula) :
    formulaNodes (substituteNFormula i n φ) = formulaNodes φ := by
  induction φ with
  | equal a b => rfl
  | conj a b ha hb | disj a b ha hb => exact congrArg Nat.succ (congrArg₂ Nat.add ha hb)
  | neg a ha => exact congrArg Nat.succ ha
  | existsReg j body ih =>
    rw [scClean_bind]
    by_cases h : j = i
    · rw [if_pos h]
    rw [if_neg h]
    exact congrArg Nat.succ ih

theorem closedValue_of_registers_nil_clean (ρ : Nat → Nat) (a : ATerm)
    (h : termRegisters a = []) : closedValue a = some (evalNumber ρ a) := by
  induction a with
  | lit n => rfl
  | ref i =>
    change [i] = [] at h
    cases h
  | plus a b ha hb =>
    obtain ⟨x,y⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) h
    rw [closedValue,ha x,hb y]
    rfl
  | times a b ha hb =>
    obtain ⟨x,y⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) h
    rw [closedValue,ha x,hb y]
    rfl

theorem scClean_both {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by rw [ha,hb]; rfl

theorem scClean_no {i : Nat} {xs : List Nat} (h : i ∉ xs) : (!member i xs) = true :=
  congrArg Bool.not ((not_member_iff i xs).mpr h)

theorem scClean_out {i : Nat} {xs : List Nat} (h : (!member i xs) = true) : i ∉ xs := by
  intro mem
  rw [(member_iff i xs).mpr mem] at h
  exact Bool.noConfusion h

theorem check_of_supported_clean {φ : NFormula} (h : Supported φ) : traceSupported φ = true := by
  induction h with
  | equal a b => rfl
  | notEqual a b => rfl
  | notLess k a b ha hb =>
    exact scClean_both (scClean_both (decide_eq_true (Eq.refl k)) (scClean_no ha)) (scClean_no hb)
  | conj ha hb iha ihb | disj ha hb iha ihb => exact scClean_both iha ihb
  | existsReg i h ih => exact ih
  | bounded i k bound hik hi hk h ih =>
    exact scClean_both (scClean_both (scClean_both (scClean_both (scClean_both
      (decide_eq_true (Eq.refl k)) (decide_eq_true (Eq.refl i))) (decide_eq_true hik))
       (scClean_no hi)) (scClean_no hk)) ih

/-- Course-of-values recursion supplies the innermost row proof directly,
    without any separate equality between proposition-valued checks. -/
theorem supported_of_check_clean (φ : NFormula) (h : traceSupported φ = true) : Supported φ := by
  refine NFormula.brecOn (motive := fun ψ => traceSupported ψ = true → Supported ψ) φ ?_ h
  intro ψ ih
  cases ψ with
  | equal a b => exact fun _ => .equal a b
  | conj a b =>
    intro chk
    have g := ConstructiveSoundness.and_true (traceSupported a) (traceSupported b) chk
    exact .conj (ih.1.1 g.1) (ih.2.1 g.2)
  | disj a b =>
    intro chk
    have g := ConstructiveSoundness.and_true (traceSupported a) (traceSupported b) chk
    exact .disj (ih.1.1 g.1) (ih.2.1 g.2)
  | existsReg i body => exact fun chk => .existsReg i (ih.1 chk)
  | neg a =>
    cases a <;> intro chk <;> try exact Bool.noConfusion chk
    case equal a b => exact .notEqual _ _
    case existsReg i body =>
      cases body <;> try exact Bool.noConfusion chk
      case equal a b =>
        cases a <;> try exact Bool.noConfusion chk
        case plus a c =>
          cases a <;> try exact Bool.noConfusion chk
          case plus a r =>
            cases r <;> try exact Bool.noConfusion chk
            case ref r =>
              cases c <;> try exact Bool.noConfusion chk
              case lit m =>
                cases m <;> try exact Bool.noConfusion chk
                case succ m =>
                  cases m <;> try exact Bool.noConfusion chk
                  change (decide (r = i) && !(member i (termRegisters a)) &&
                    !(member i (termRegisters b))) = true at chk
                  obtain ⟨e,hb⟩ := ConstructiveSoundness.and_true _ _ chk
                  obtain ⟨g,ha⟩ := ConstructiveSoundness.and_true _ _ e
                  have ri := of_decide_eq_true g
                  subst r
                  exact .notLess i a b (scClean_out ha) (scClean_out hb)
      case conj a b =>
        cases a <;> try exact Bool.noConfusion chk
        case neg a =>
          cases a <;> try exact Bool.noConfusion chk
          case existsReg k a =>
            cases a <;> try exact Bool.noConfusion chk
            case equal a s =>
              cases a <;> try exact Bool.noConfusion chk
              case plus a c =>
                cases a <;> try exact Bool.noConfusion chk
                case plus bound r =>
                  cases r <;> try exact Bool.noConfusion chk
                  case ref r =>
                    cases c <;> try exact Bool.noConfusion chk
                    case lit m =>
                      cases m <;> try exact Bool.noConfusion chk
                      case succ m =>
                        cases m <;> try exact Bool.noConfusion chk
                        cases s <;> try exact Bool.noConfusion chk
                        case ref s =>
                          cases b <;> try exact Bool.noConfusion chk
                          case neg row =>
                            change (decide (r = k) && decide (s = i) && decide (k ≠ i) &&
                              !(member i (termRegisters bound)) &&
                              !(member k (termRegisters bound)) && traceSupported row) = true at chk
                            obtain ⟨e,hr⟩ := ConstructiveSoundness.and_true _ _ chk
                            obtain ⟨d,hk⟩ := ConstructiveSoundness.and_true _ _ e
                            obtain ⟨c,hi⟩ := ConstructiveSoundness.and_true _ _ d
                            obtain ⟨b,ne⟩ := ConstructiveSoundness.and_true _ _ c
                            obtain ⟨eqr,eqs⟩ := ConstructiveSoundness.and_true _ _ b
                            have rk := of_decide_eq_true eqr
                            have si := of_decide_eq_true eqs
                            subst r
                            subst s
                            exact .bounded i k bound (of_decide_eq_true ne)
                              (scClean_out hi) (scClean_out hk) (ih.2.2.2.2.1 hr)

theorem scClean_keep {k : Nat} {a : ATerm} (h : k ∉ termRegisters a) (i n : Nat) :
    k ∉ termRegisters (substituteA i (.lit n) a) := by
  rw [termRegisters_substitute_clean]
  exact fun v => h ((mem_removeRegister _ _ _).mp v).2

theorem scClean_subLess {k i : Nat} (h : k ≠ i) (n : Nat) (a b : ATerm) :
    substituteNFormula i n (lessAt k a b) =
      lessAt k (substituteA i (.lit n) a) (substituteA i (.lit n) b) := by
  unfold lessAt
  rw [scClean_bind,if_neg h]
  change NFormula.existsReg k (.equal (.plus (.plus (substituteA i (.lit n) a)
    (substituteA i (.lit n) (.ref k))) (.lit 1)) (substituteA i (.lit n) b)) = _
  rw [scClean_ref,if_neg h]

theorem supported_substitute_clean {φ : NFormula} (h : Supported φ) (j n : Nat) :
    Supported (substituteNFormula j n φ) := by
  induction h with
  | equal a b => exact .equal _ _
  | notEqual a b => exact .notEqual _ _
  | notLess k a b ha hb =>
    change Supported (.neg (substituteNFormula j n (lessAt k a b)))
    by_cases hkj : k = j
    · unfold lessAt
      rw [scClean_bind,if_pos hkj]
      exact .notLess k a b ha hb
    rw [scClean_subLess hkj]
    exact .notLess k _ _ (scClean_keep ha j n) (scClean_keep hb j n)
  | conj ha hb iha ihb => exact .conj iha ihb
  | disj ha hb iha ihb => exact .disj iha ihb
  | existsReg i h ih =>
    rw [scClean_bind]
    by_cases hij : i = j
    · rw [if_pos hij]
      exact .existsReg i h
    rw [if_neg hij]
    exact .existsReg i ih
  | @bounded i k bound row hik hi hk h ih =>
    change Supported (.neg (substituteNFormula j n (.existsReg i
      (.conj (.neg (lessAt k bound (.ref i))) (.neg row)))))
    rw [scClean_bind]
    by_cases hij : i = j
    · rw [if_pos hij]
      exact .bounded i k bound hik hi hk h
    rw [if_neg hij]
    change Supported (.neg (.existsReg i (.conj
      (.neg (substituteNFormula j n (lessAt k bound (.ref i))))
      (.neg (substituteNFormula j n row)))))
    by_cases hkj : k = j
    · unfold lessAt
      rw [scClean_bind,if_pos hkj]
      exact .bounded i k bound hik hi hk ih
    rw [scClean_subLess hkj,scClean_ref,if_neg hij]
    exact .bounded i k _ hik (scClean_keep hi j n) (scClean_keep hk j n) ih

open ConstructiveTraceChecker
open ConstructiveSoundness

theorem scClean_lessRegs {k : Nat} {a b : ATerm}
    (ha : k ∉ termRegisters a) (hb : k ∉ termRegisters b) :
    formulaRegisters (lessAt k a b) = termRegisters a ++ termRegisters b := by
  change removeRegister k (((termRegisters a ++ [k]) ++ []) ++ termRegisters b) = _
  rw [remove_append_clean,remove_append_clean,remove_append_clean,scClean_drop,
    remove_absent_clean _ _ ha,remove_absent_clean _ _ hb]
  have nil (xs : List Nat) : xs ++ [] = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  exact congrArg (fun xs => xs ++ termRegisters b)
    ((nil (termRegisters a ++ [])).trans (nil (termRegisters a)))

theorem scClean_boundRegs {i k : Nat} {bound : ATerm} (row : NFormula)
    (hik : k ≠ i) (hi : i ∉ termRegisters bound) (hk : k ∉ termRegisters bound) :
    formulaRegisters (boundedAt i k bound row) =
      termRegisters bound ++ removeRegister i (formulaRegisters row) := by
  have href : k ∉ termRegisters (.ref i) := by
    intro g
    cases (mem_cons_iff k i []).mp g with
    | inl h => exact hik h
    | inr h => exact List.not_mem_nil h
  change removeRegister i (formulaRegisters (lessAt k bound (.ref i)) ++ formulaRegisters row) = _
  rw [scClean_lessRegs hk href,remove_append_clean,remove_append_clean,remove_absent_clean _ _ hi]
  change (termRegisters bound ++ removeRegister i [i]) ++ _ = _
  rw [scClean_drop]
  have nil (xs : List Nat) : xs ++ [] = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  exact congrArg (fun xs => xs ++ removeRegister i (formulaRegisters row)) (nil (termRegisters bound))

theorem scClean_lessIntro (ρ : Nat → Nat) (k : Nat) (a b : ATerm) (m n : Nat)
    (ha : closedValue a = some m) (hb : closedValue b = some n)
    (hlt : m < n) : numberFormula ρ (lessAt k a b) := by
  obtain ⟨v,h⟩ := le_add_witness hlt
  refine ⟨v,?_⟩
  exact (congrArg (fun x => x + 1) (congrArg₂ Nat.add
    (eval_closed (Function.update ρ k v) a m ha) (Function.update_self k v ρ))).trans
    ((Nat.add_right_comm m v 1).trans (h.symm.trans (eval_closed (Function.update ρ k v) b n hb).symm))

theorem scClean_boundElim (ρ : Nat → Nat) (i k : Nat) (bound : ATerm)
    (row : NFormula) (B : Nat) (hb : closedValue bound = some B) (hk : k ≠ i)
    (ht : numberFormula ρ (boundedAt i k bound row)) (j : Nat) (hj : j ≤ B) :
    ¬¬ numberFormula (Function.update ρ i j) row := by
  intro f
  apply ht
  refine ⟨j,?_,f⟩
  rintro ⟨v,hv⟩
  have hi := (Function.update_of_ne hk.symm v (Function.update ρ i j)).trans
    (Function.update_self i j ρ)
  have e : B + v + 1 = j :=
    (congrArg (fun x => x + 1) (congrArg₂ Nat.add
      (eval_closed (Function.update (Function.update ρ i j) k v) bound B hb)
      (Function.update_self k v (Function.update ρ i j)))).symm.trans (hv.trans hi)
  exact Nat.not_lt_of_ge hj (e ▸ Nat.lt_succ_of_le (Nat.le_add_right B v))

theorem scClean_equal (ρ : Nat → Nat) (a b : ATerm)
    (ha : termRegisters a = []) (hb : termRegisters b = [])
    (ht : evalNumber ρ a = evalNumber ρ b) :
    infer (.base (.eq (.closed (a,b)))) = some (.equal a b) := by
  have hc : checkClosedConstructive (a,b) = true := by
    change OptionLeafCore.checkEq (closedValue a) (closedValue b) = true
    rw [closedValue_of_registers_nil_clean ρ _ ha,closedValue_of_registers_nil_clean ρ _ hb,ht]
    exact decide_eq_true (Eq.refl (evalNumber ρ b))
  have me : inferAProofConstructive (.closed (a,b)) = some (a,b) := if_pos hc
  change (do
    let e ← inferAProofConstructive (.closed (a,b))
    pure (NFormula.equal e.1 e.2)) = _
  rw [me]
  rfl

theorem scClean_unequal (ρ : Nat → Nat) (a b : ATerm)
    (ha : termRegisters a = []) (hb : termRegisters b = [])
    (ht : evalNumber ρ a ≠ evalNumber ρ b) :
    infer (.base (.neqClosed a b)) = some (.neg (.equal a b)) := by
  have hc : checkClosedNeConstructive a b = true := by
    change OptionLeafCore.checkNe (closedValue a) (closedValue b) = true
    rw [closedValue_of_registers_nil_clean ρ _ ha,closedValue_of_registers_nil_clean ρ _ hb]
    exact decide_eq_true ht
  exact if_pos hc

theorem scClean_finite (M : Prop → Prop) (put : ∀ {A}, A → M A)
    (bind : ∀ {A B}, M A → (A → M B) → M B) (P : Nat → Prop) (n : Nat)
    (h : ∀ j, j < n → M (P j)) : M (∀ j, j < n → P j) := by
  induction n with
  | zero => exact put (fun j hj => (Nat.not_lt_zero j hj).elim)
  | succ n ih =>
    apply bind (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))
    intro prior
    apply bind (h n (Nat.lt_succ_self n))
    intro last
    apply put
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact last
    exact prior j lt

/-- The only use of stability below is at instantiated bounded rows.
    The same structural proof constructs either actual or double-negated evidence. -/
theorem scClean_build (M : Prop → Prop) (put : ∀ {A}, A → M A)
    (bind : ∀ {A B}, M A → (A → M B) → M B)
    (ρ : Nat → Nat)
    (recover : ∀ φ, Supported φ → formulaRegisters φ = [] →
      (¬¬numberFormula ρ φ) → M (numberFormula ρ φ))
    (φ : NFormula) (hs : Supported φ) (hc : formulaRegisters φ = [])
    (ht : numberFormula ρ φ) :
    M (∃ p : TraceProof, infer p = some φ) := by
  suffices gen : ∀ n ψ, formulaNodes ψ = n → Supported ψ → formulaRegisters ψ = [] →
      numberFormula ρ ψ → M (∃ p : TraceProof, infer p = some ψ) from
    gen _ φ rfl hs hc ht
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih ψ hn hs hc ht
  subst n
  cases hs with
  | equal a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) hc
    exact put ⟨_,scClean_equal ρ a b ca cb ht⟩
  | notEqual a b =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := termRegisters a) (ys := termRegisters b) hc
    exact put ⟨_,scClean_unequal ρ a b ca cb ht⟩
  | notLess k a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil ((scClean_lessRegs ha hb).symm.trans hc)
    have va := closedValue_of_registers_nil_clean ρ a ca
    have vb := closedValue_of_registers_nil_clean ρ b cb
    have le : evalNumber ρ b ≤ evalNumber ρ a :=
      Nat.le_of_not_gt (fun g => ht (scClean_lessIntro ρ k a b _ _ va vb g))
    exact put ⟨_,infer_closed_of_values k a b _ _ va vb le⟩
  | @conj a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := formulaRegisters a) (ys := formulaRegisters b) hc
    apply bind (ih _ (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a) (formulaNodes b)))
      a rfl ha ca ht.1)
    rintro ⟨pa,ea⟩
    apply bind (ih _ (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b) (formulaNodes a)))
      b rfl hb cb ht.2)
    rintro ⟨pb,eb⟩
    exact put ⟨.conj pa pb,by rw [infer_conj,ea,eb]; rfl⟩
  | @disj a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := formulaRegisters a) (ys := formulaRegisters b) hc
    cases ht with
    | inl g =>
      apply bind (ih _ (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a) (formulaNodes b)))
        a rfl ha ca g)
      rintro ⟨pa,ea⟩
      exact put ⟨.disjLeft pa b,by rw [infer_left,ea]; rfl⟩
    | inr g =>
      apply bind (ih _ (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b) (formulaNodes a)))
        b rfl hb cb g)
      rintro ⟨pb,eb⟩
      exact put ⟨.disjRight a pb,by rw [infer_right,eb]; rfl⟩
  | @existsReg i body h =>
    obtain ⟨j,hj⟩ := ht
    have cs := (formulaRegisters_substitute_clean i j body).trans hc
    have ts := (formula_substitution ρ i j body).mpr hj
    apply bind (ih _ (Nat.lt_succ_self (formulaNodes body)) _ (formulaNodes_substitute_clean i j body)
      (supported_substitute_clean h i j) cs ts)
    rintro ⟨p,e⟩
    apply put
    refine ⟨.existsIntro i j body p,?_⟩
    rw [infer_exists,e]
    exact if_pos (Eq.refl (substituteNFormula i j body))
  | @bounded i k b row hik hi hk hs =>
    obtain ⟨cb,cr⟩ := scClean_nil ((scClean_boundRegs row hik hi hk).symm.trans hc)
    let B := evalNumber ρ b
    have hb : closedValue b = some B := closedValue_of_registers_nil_clean ρ b cb
    have smaller : formulaNodes row < formulaNodes (boundedAt i k b row) := by
      have g := Nat.le_add_left (formulaNodes row + 1) (formulaNodes (.neg (lessAt k b (.ref i))))
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt g))
    have each (j : Nat) (hj : j < B+1) :
        M (∃ p : TraceProof, infer p = some (substituteNFormula i j row)) := by
      have cs := (formulaRegisters_substitute_clean i j row).trans cr
      have sub := supported_substitute_clean hs i j
      have nn := scClean_boundElim ρ i k b row B hb hik ht j (Nat.le_of_lt_succ hj)
      have dt : ¬¬ numberFormula ρ (substituteNFormula i j row) :=
        fun deny => nn (fun t => deny ((formula_substitution ρ i j row).mpr t))
      exact bind (recover _ sub cs dt) (fun t =>
        ih _ smaller _ (formulaNodes_substitute_clean i j row) sub cs t)
    apply bind (scClean_finite M put bind
      (fun j => ∃ p : TraceProof, infer p = some (substituteNFormula i j row)) (B+1) each)
    intro hall
    obtain ⟨children,len,check⟩ := children_from_derivations i row 0 (B+1)
      (fun j hj => by rw [Nat.zero_add]; exact hall j hj)
    apply put
    refine ⟨.bounded i k b row children,?_⟩
    rw [infer_bounded,hb]
    change (if k ≠ i ∧ children.length = B+1 ∧ checkChildren i row 0 children = true
      then some (boundedAt i k b row) else none) = _
    exact if_pos ⟨hik,len,check⟩

-- Source work-intrinsic-motion-frame/replace/Scope.lean 610-617
theorem scClean_closed (φ : NFormula) : formulaClosed φ = true ↔ formulaRegisters φ = [] := by
  unfold formulaClosed
  cases formulaRegisters φ with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons j js => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

theorem scClean_checked (φ : NFormula) : traceSupported φ = true ↔ Supported φ :=
  ⟨supported_of_check_clean φ,check_of_supported_clean⟩
-- Source work-intrinsic-observed-return/search/Unique.lean 12-20
def scOne_derivation : Prop :=
  ∀ (φ : NFormula) (hs : Supported φ) (hclosed : formulaRegisters φ = [])
    (ρ : Nat → Nat) (htrue : numberFormula ρ φ),
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ

def scOne_complete : Prop :=
  ∀ (φ : NFormula) (hclosed : formulaClosed φ = true) (hsupported : traceSupported φ = true)
    (ρ : Nat → Nat) (htrue : numberFormula ρ φ),
    ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ
end Concise.ConstructiveScope

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop} {e : X} {K L : X → X → X → Prop}


open Drk.Logicality.NativeArithmetic Concise.ConstructiveScope

theorem bs_scope_decide (lp : hr_lpo) (ρ : Nat → Nat) (φ : NFormula) : numberFormula ρ φ ∨ ¬ numberFormula ρ φ := by
  induction φ generalizing ρ with
  | equal a b => exact Decidable.em (evalNumber ρ a = evalNumber ρ b)
  | conj a b ha hb =>
    rcases ha ρ with u|u
    · exact (hb ρ).imp (fun v => ⟨u,v⟩) (fun v p => v p.2)
    exact .inr fun p => u p.1
  | disj a b ha hb =>
    rcases ha ρ with u|u
    · exact .inl (.inl u)
    exact (hb ρ).imp Or.inr (fun v p => Or.elim p u v)
  | neg a ha => exact (ha ρ).elim (fun p => .inr (fun q => q p)) Or.inl
  | existsReg i φ ih =>
    rcases lp (fun n => numberFormula (Function.update ρ i n) φ) (fun n => ih _) with no|yes
    · exact .inr fun ⟨n,k⟩ => no n k
    exact .inl yes

theorem bs_search_both (h : rf_solution Q e K L) (rv : rv_return K) (u : Range.Unique K) :
    scOne_derivation ∧ scOne_complete := by
  have lp := (rv_radial_cost h rv).mp u
  have d : scOne_derivation := fun φ hs hc ρ ht =>
    scClean_build (fun A => A) (fun v => v) (fun v f => f v) ρ
      (fun ψ _ _ nn => (bs_scope_decide lp ρ ψ).resolve_right nn) φ hs hc ht
  exact ⟨d,fun φ hc hs => d φ ((scClean_checked φ).mp hs) ((scClean_closed φ).mp hc)⟩

theorem bs_search_local (h : rf_solution Q e K L) (loc : pm_local K e) (u : Range.Unique K) :
    scOne_derivation ∧ scOne_complete :=
  bs_search_both h ((pm_local_iff h).mp loc).1 u

/-- Both proof-existence statements are recorded at every pair of finite depths. -/
theorem bs_search_record (h : rf_solution Q e K L) (rv : rv_return K) (u : Range.Unique K)
    (n m : Nat) : fold_record K n (fold_record L m (scOne_derivation ∧ scOne_complete)) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  exact (fold n _).1.mpr ((fold m _).2.mpr (bs_search_both h rv u))

/- Four literal statements. Removing just the outer geometric parameters
and hypotheses exposes exactly the archived binder order. -/

theorem bs_return_derivation (h : rf_solution Q e K L) (rv : rv_return K) (u : Range.Unique K) :
    ∀ (φ : NFormula) (hs : Supported φ) (hclosed : formulaRegisters φ = [])
      (ρ : Nat → Nat) (htrue : numberFormula ρ φ),
      ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ
    := (bs_search_both h rv u).1

theorem bs_return_complete (h : rf_solution Q e K L) (rv : rv_return K) (u : Range.Unique K) :
    ∀ (φ : NFormula) (hclosed : formulaClosed φ = true) (hsupported : traceSupported φ = true)
      (ρ : Nat → Nat) (htrue : numberFormula ρ φ),
      ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ
    := (bs_search_both h rv u).2

theorem bs_local_derivation (h : rf_solution Q e K L) (loc : pm_local K e) (u : Range.Unique K) :
    ∀ (φ : NFormula) (hs : Supported φ) (hclosed : formulaRegisters φ = [])
      (ρ : Nat → Nat) (htrue : numberFormula ρ φ),
      ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ
    := (bs_search_local h loc u).1

theorem bs_local_complete (h : rf_solution Q e K L) (loc : pm_local K e) (u : Range.Unique K) :
    ∀ (φ : NFormula) (hclosed : formulaClosed φ = true) (hsupported : traceSupported φ = true)
      (ρ : Nat → Nat) (htrue : numberFormula ρ φ),
      ∃ p : TraceProof, ConstructiveTraceChecker.infer p = some φ
    := (bs_search_local h loc u).2

#print axioms bs_scope_decide
#print axioms bs_search_both
#print axioms bs_search_local
#print axioms bs_search_record
#print axioms bs_return_derivation
#print axioms bs_return_complete
#print axioms bs_local_derivation
#print axioms bs_local_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

