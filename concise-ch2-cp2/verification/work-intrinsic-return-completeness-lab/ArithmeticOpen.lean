import Scope

/-! Two original assertions, and what either one would decide about
finite systems of arithmetic equations with unbounded witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
set_option genInjectivity false
namespace Concise.ConstructiveScope.ArithmeticSearch
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

/-- Type of the original structural theorem, binder order included. -/
def Derivation : Prop :=
  ∀ (φ : NFormula), Supported φ → formulaRegisters φ = [] → ∀ ρ : Nat → Nat,
    numberFormula ρ φ → ∃ p : TraceProof, infer p = some φ

/-- Type of the original Boolean interface. -/
def Complete : Prop :=
  ∀ (φ : NFormula), formulaClosed φ = true → traceSupported φ = true → ∀ ρ : Nat → Nat,
    numberFormula ρ φ → ∃ p : TraceProof, infer p = some φ

def Stable : Prop :=
  ∀ (ρ : Nat → Nat) (φ : NFormula), Supported φ →
    (¬¬ numberFormula ρ φ) → numberFormula ρ φ

theorem complete_iff_derivation : Complete ↔ Derivation :=
  ⟨fun c φ hs hc => c φ ((scClean_closed φ).mpr hc) ((scClean_checked φ).mpr hs),
   fun d φ hc hs => d φ ((scClean_checked φ).mp hs) ((scClean_closed φ).mp hc)⟩

/-- Eliminate free registers by substituting their assigned values.
    Pointwise agreement suffices, so equality of functions isn't needed. -/
theorem stable_open (d : Derivation) : Stable := by
  intro ρ φ hs
  suffices h : ∀ (xs : List Nat) (ψ : NFormula), Supported ψ →
      (∀ j, j ∈ formulaRegisters ψ → j ∈ xs) →
      (¬¬numberFormula ρ ψ) → numberFormula ρ ψ from
    h (formulaRegisters φ) φ hs (fun _ hj => hj)
  intro xs
  induction xs with
  | nil =>
    intro ψ sup sub
    have cl : formulaRegisters ψ = [] := by
      cases e : formulaRegisters ψ with
      | nil => rfl
      | cons i is => exact False.elim (List.not_mem_nil (sub i (by rw [e]; exact .head _)))
    exact (scClean_derivation_iff ρ).mp (fun q a b => d q a b ρ) ψ sup cl
  | cons i xs ih =>
    intro ψ sup sub nn
    have same : numberFormula ρ (substituteNFormula i (ρ i) ψ) ↔ numberFormula ρ ψ := by
      apply Iff.trans (formula_substitution ρ i (ρ i) ψ)
      apply formula_congr
      intro j
      by_cases h : j = i
      · subst j
        exact Function.update_self _ _ _
      exact Function.update_of_ne h _ _
    apply same.mp
    apply ih _ (supported_substitute_clean sup i (ρ i))
    · intro j hj
      rw [formulaRegisters_substitute_clean] at hj
      obtain ⟨ne,mem⟩ := (mem_removeRegister _ _ _).mp hj
      exact ((mem_cons_iff _ _ _).mp (sub j mem)).resolve_left ne
    exact fun deny => nn (fun yes => deny (same.mpr yes))

theorem derivation_iff_stable : Derivation ↔ Stable :=
  ⟨stable_open, fun s φ hs hc ρ =>
    (scClean_derivation_iff ρ).mpr (fun q a _ => s ρ q a) φ hs hc⟩

theorem term_agree (a : ATerm) (ρ σ : Nat → Nat)
    (h : ∀ i, i ∈ termRegisters a → ρ i = σ i) : evalNumber ρ a = evalNumber σ a := by
  induction a with
  | lit n => rfl
  | ref i => exact h i (.head _)
  | plus a b ha hb =>
    exact congrArg₂ Nat.add
      (ha (fun j hj => h j (List.mem_append_left (termRegisters b) hj)))
      (hb (fun j hj => h j (List.mem_append_right (termRegisters a) hj)))
  | times a b ha hb =>
    exact congrArg₂ Nat.mul
      (ha (fun j hj => h j (List.mem_append_left (termRegisters b) hj)))
      (hb (fun j hj => h j (List.mem_append_right (termRegisters a) hj)))

/-- Quantify a finite list of registers. Repeating an index is harmless. -/
def bindVars (p : NFormula) : List Nat → NFormula
  | [] => p
  | i :: is => .existsReg i (bindVars p is)

theorem bind_supported {p : NFormula} (h : Supported p) (xs : List Nat) :
    Supported (bindVars p xs) := by
  induction xs with
  | nil => exact h
  | cons i is ih => exact .existsReg i ih

theorem bind_closed (p : NFormula) : formulaRegisters (bindVars p (formulaRegisters p)) = [] := by
  have outside (xs : List Nat) (j : Nat) (h : j ∈ formulaRegisters (bindVars p xs)) :
      j ∈ formulaRegisters p ∧ j ∉ xs := by
    induction xs with
    | nil => exact ⟨h,List.not_mem_nil⟩
    | cons i is ih =>
      obtain ⟨ne,m⟩ := (mem_removeRegister i j (formulaRegisters (bindVars p is))).mp h
      exact ⟨(ih m).1,fun e => (ih m).2 (((mem_cons_iff _ _ _).mp e).resolve_left ne)⟩
  cases e : formulaRegisters (bindVars p (formulaRegisters p)) with
  | nil => rfl
  | cons i is =>
    obtain ⟨yes,no⟩ := outside (formulaRegisters p) i (by rw [e]; exact .head _)
    exact (no yes).elim

def equation (a b : ATerm) : NFormula :=
  bindVars (.equal a b) (formulaRegisters (.equal a b))

theorem equation_iff (a b : ATerm) (ρ : Nat → Nat) :
    numberFormula ρ (equation a b) ↔ ∃ σ : Nat → Nat, evalNumber σ a = evalNumber σ b := by
  let p := NFormula.equal a b
  constructor
  · have out (xs : List Nat) (τ : Nat → Nat) (h : numberFormula τ (bindVars p xs)) :
        ∃ σ : Nat → Nat, evalNumber σ a = evalNumber σ b := by
      induction xs generalizing τ with
      | nil => exact ⟨τ,h⟩
      | cons i is ih =>
        obtain ⟨n,hn⟩ := h
        exact ih _ hn
    exact out _ ρ
  rintro ⟨σ,yes⟩
  have fill (xs : List Nat) (τ : Nat → Nat)
      (h : ∀ j, j ∈ formulaRegisters p → j ∉ xs → τ j = σ j) :
      numberFormula τ (bindVars p xs) := by
    induction xs generalizing τ with
    | nil =>
      exact (term_agree a τ σ (fun i hi =>
        h i (List.mem_append_left (termRegisters b) hi) List.not_mem_nil)).trans
        (yes.trans (term_agree b τ σ (fun i hi =>
          h i (List.mem_append_right (termRegisters a) hi) List.not_mem_nil)).symm)
    | cons i is ih =>
      refine ⟨σ i, ih _ ?_⟩
      intro j hj absent
      by_cases eq : j = i
      · subst j
        exact Function.update_self _ _ _
      exact (Function.update_of_ne eq _ _).trans
        (h j hj (fun c => absent (((mem_cons_iff _ _ _).mp c).resolve_left eq)))
  exact fill (formulaRegisters p) ρ (fun _ hi he => (he hi).elim)

/-- Markov's principle for solvability over Nat of arbitrary pairs of
    polynomials built from literals, variables, addition and multiplication. -/
def PolynomialMarkov : Prop :=
  ∀ a b : ATerm, (¬¬ ∃ σ : Nat → Nat, evalNumber σ a = evalNumber σ b) →
                    ∃ σ : Nat → Nat, evalNumber σ a = evalNumber σ b

theorem polynomial_markov (d : Derivation) : PolynomialMarkov := by
  intro a b nn
  let ρ : Nat → Nat := fun _ => 0
  have e := equation_iff a b ρ
  apply e.mp
  apply (scClean_derivation_iff ρ).mp (fun p s c => d p s c ρ)
    (equation a b) (bind_supported (.equal _ _) _) (bind_closed _)
  exact fun deny => nn (fun yes => deny (e.mpr yes))

#print axioms Derivation
#print axioms Complete
#print axioms Stable
#print axioms complete_iff_derivation
#print axioms stable_open
#print axioms derivation_iff_stable
#print axioms term_agree
#print axioms bindVars
#print axioms bind_supported
#print axioms bind_closed
#print axioms equation
#print axioms equation_iff
#print axioms PolynomialMarkov
#print axioms polynomial_markov
