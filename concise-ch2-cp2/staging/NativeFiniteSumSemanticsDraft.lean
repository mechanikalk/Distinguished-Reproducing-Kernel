import Concise.NativeFiniteSumCore
import Concise.NativeEqualitySemantics
import Concise.NativeUniquePairSemantics

/-! A row assigns arbitrary complex values to all bound variables. Semantics
quantifies over every finite list of rows, including the empty list. -/
noncomputable section
namespace Concise.NativeFiniteSumSemantics
open NativeGeometryCore NativeGeometrySemantics NativeIdealSemantics
open NativeUniquePairSemantics NativeFiniteSumCore

def instantiate : List Nat → (Nat → ℂ) → (Nat → ℂ) → Nat → ℂ
  | [], ρ, _ => ρ
  | i :: is, ρ, σ => instantiate is (Function.update ρ i (σ i)) σ

def evalSum (binders : List Nat) (ρ : Nat → ℂ) (t : Term) : List (Nat → ℂ) → ℂ
  | [] => 0
  | σ :: rows => evalTerm (instantiate binders ρ σ) t + evalSum binders ρ t rows

def evalMatrix (p : Problem) (ρ : Nat → ℂ) : Prop :=
  ContextHolds ρ p.guards ∧ EqHolds ρ p.premises →
    ∀ rows, evalSum p.binders ρ p.left rows = evalSum p.binders ρ p.right rows

def evalProblem (p : Problem) (ρ : Nat → ℂ) : Prop :=
  allParameters p.parameters (evalMatrix p) ρ

def HoldsProblem (p : Problem) : Prop := ∀ ρ, evalProblem p ρ

theorem allParameters_self (indices : List Nat) (body : (Nat → ℂ) → Prop) (ρ : Nat → ℂ)
    (h : allParameters indices body ρ) : body ρ := by
  induction indices generalizing ρ with
  | nil => exact h
  | cons i is ih =>
    have hi := ih (Function.update ρ i (ρ i)) (h (ρ i))
    simpa only [Function.update_eq_self] using hi

theorem holds_iff_matrices (p : Problem) : HoldsProblem p ↔ ∀ ρ, evalMatrix p ρ := by
  constructor
  · intro h ρ
    exact allParameters_self p.parameters (evalMatrix p) ρ (h ρ)
  · intro h
    exact allParameters_of_forall p.parameters (evalMatrix p) h

theorem eval_instantiate (binders : List Nat) (ρ σ : Nat → ℂ) (t : Term)
    (h : ∀ i ∈ binders, occurs i t = false) :
    evalTerm (instantiate binders ρ σ) t = evalTerm ρ t := by
  induction binders generalizing ρ with
  | nil => rfl
  | cons i is ih =>
    exact (ih (Function.update ρ i (σ i))
      (fun j hj => h j (List.mem_cons_of_mem i hj))).trans
      (evalTerm_update_of_not_occurs ρ i (σ i) t (h i List.mem_cons_self))

theorem scope_independent (p : Problem) (h : wellScoped p = true)
    (t : Term) (ht : t ∈ scopeTerms p) :
    ∀ i ∈ p.binders, occurs i t = false := by
  simp only [wellScoped, Bool.and_eq_true, List.all_eq_true] at h
  intro i hi
  exact independent_not_occurs i (scopeTerms p) t (h.2 i hi) ht

theorem guards_instantiate (p : Problem) (h : wellScoped p = true)
    (ρ σ : Nat → ℂ) (hg : ContextHolds ρ p.guards) :
    ContextHolds (instantiate p.binders ρ σ) p.guards := by
  intro t ht
  rw [eval_instantiate p.binders ρ σ t
    (scope_independent p h t (List.mem_append_left _ ht))]
  exact hg t ht

theorem premises_instantiate (p : Problem) (h : wellScoped p = true)
    (ρ σ : Nat → ℂ) (he : EqHolds ρ p.premises) :
    EqHolds (instantiate p.binders ρ σ) p.premises := by
  intro e he'
  obtain ⟨hl, hr⟩ := equationTerms_mem e p.premises he'
  rw [eval_instantiate p.binders ρ σ e.1
    (scope_independent p h e.1 (List.mem_append_right _ hl)),
    eval_instantiate p.binders ρ σ e.2
    (scope_independent p h e.2 (List.mem_append_right _ hr))]
  exact he e he'

theorem evalSum_congr (binders : List Nat) (ρ : Nat → ℂ) (left right : Term)
    (h : ∀ σ, evalTerm (instantiate binders ρ σ) left =
      evalTerm (instantiate binders ρ σ) right) (rows : List (Nat → ℂ)) :
    evalSum binders ρ left rows = evalSum binders ρ right rows := by
  induction rows with
  | nil => rfl
  | cons σ rows ih => exact congrArg₂ (· + ·) (h σ) ih

theorem check_matrix_sound (proof : NativeEqualityCore.Proof) (p : Problem)
    (h : NativeFiniteSumCore.check proof p = true) (ρ : Nat → ℂ) : evalMatrix p ρ := by
  simp only [NativeFiniteSumCore.check, Bool.and_eq_true] at h
  rintro ⟨hg, he⟩ rows
  apply evalSum_congr
  intro σ
  exact NativeEqualitySemantics.check_sound (instantiate p.binders ρ σ)
    p.guards p.premises proof p.left p.right (guards_instantiate p h.1 ρ σ hg)
    (premises_instantiate p h.1 ρ σ he) h.2

theorem check_sound (proof : NativeEqualityCore.Proof) (p : Problem)
    (h : NativeFiniteSumCore.check proof p = true) : HoldsProblem p :=
  allParameters_of_forall p.parameters (evalMatrix p) (check_matrix_sound proof p h)

end Concise.NativeFiniteSumSemantics
