import Drk.Papers.Logicality.NativeQuantifiers

/-! Constructive scope data for the unchanged inherited term/formula syntax.
Lists retain duplicate free occurrences. Binding removes every occurrence of its
index. This file imports existing syntax; it is not a Mathlib-free foundation or
an assertion of constructive completeness for semantic bounded universals. -/
namespace Concise.ConstructiveScopeDraft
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

end Concise.ConstructiveScopeDraft
