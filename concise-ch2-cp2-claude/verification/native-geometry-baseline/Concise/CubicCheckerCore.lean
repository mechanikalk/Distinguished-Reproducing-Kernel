import Init
import Concise.CompactCubicCore

/-!
# Constructive checking of the cubic coefficient certificate

This closed arithmetic fragment has literal/addition terms, equality/conjunction
formulas, and explicit calculation/conjunction certificates. The checker computes
its conclusion; soundness is proved from the definitions, not supplied as an
interface or truth premise. Its finite cubic certificate checks all sixteen
coefficients in the bounding square, and support calculations extend the result
to every exponent. Translation to the unchanged inherited checker is separate.
-/

namespace Concise.CubicCheckerCore

open CompactCubicCore

-- Suppress unused constructor equality lemmas, whose generated proofs use
-- propositional extensionality. Constructors and structural recursion remain.
set_option genInjectivity false in
inductive Term where
  | lit (n : Nat)
  | plus (a b : Term)
  deriving DecidableEq

set_option genInjectivity false in
inductive Formula where
  | equal (a b : Term)
  | conj (a b : Formula)
  deriving DecidableEq

set_option genInjectivity false in
inductive Proof where
  | refl (a : Term)
  | closed (a b : Term)
  | conj (p q : Proof)

def evalTerm : Term → Nat
  | .lit n => n
  | .plus a b => evalTerm a + evalTerm b

def Holds : Formula → Prop
  | .equal a b => evalTerm a = evalTerm b
  | .conj a b => Holds a ∧ Holds b

def checkClosed (a b : Term) : Bool := decide (evalTerm a = evalTerm b)

/-- Infer a conclusion only after actually checking each arithmetic leaf. -/
def infer : Proof → Option Formula
  | .refl a => some (.equal a a)
  | .closed a b => if checkClosed a b then some (.equal a b) else none
  | .conj p q => do return .conj (← infer p) (← infer q)

def check (p : Proof) (φ : Formula) : Bool := decide (infer p = some φ)

theorem infer_closed_of_checked (a b : Term) (h : checkClosed a b = true) :
    infer (.closed a b) = some (.equal a b) := by
  change (if checkClosed a b then some (Formula.equal a b) else none) = _
  rw [h]
  rfl

theorem infer_conj_of_infers {p q : Proof} {a b : Formula}
    (hp : infer p = some a) (hq : infer q = some b) :
    infer (.conj p q) = some (.conj a b) := by
  change (infer p >>= fun a => infer q >>= fun b => some (Formula.conj a b)) = _
  rw [hp, hq]
  rfl

theorem infer_sound (p : Proof) (φ : Formula) (h : infer p = some φ) : Holds φ := by
  induction p generalizing φ with
  | refl a => cases Option.some.inj h; rfl
  | closed a b =>
    cases hc : checkClosed a b with
    | false =>
      change (if checkClosed a b then some (.equal a b) else none) = some φ at h
      rw [hc] at h
      cases h
    | true =>
      change (if checkClosed a b then some (.equal a b) else none) = some φ at h
      rw [hc] at h
      cases Option.some.inj h
      change evalTerm a = evalTerm b
      exact of_decide_eq_true hc
  | conj p q hp hq =>
    cases hi : infer p with
    | none =>
      change (infer p >>= fun a => infer q >>= fun b => some (.conj a b)) = some φ at h
      rw [hi] at h
      cases h
    | some a =>
      cases hj : infer q with
      | none =>
        change (infer p >>= fun a => infer q >>= fun b => some (.conj a b)) = some φ at h
        rw [hi, hj] at h
        cases h
      | some b =>
        change (infer p >>= fun a => infer q >>= fun b => some (.conj a b)) = some φ at h
        rw [hi, hj] at h
        cases Option.some.inj h
        exact ⟨hp _ hi, hq _ hj⟩

theorem check_of_infer (p : Proof) (φ : Formula) (h : infer p = some φ) :
    check p φ = true := decide_eq_true h

theorem check_sound (p : Proof) (φ : Formula) (h : check p φ = true) : Holds φ :=
  infer_sound p φ (of_decide_eq_true h)

/-- Retain every summand of the distributed polynomial as literal/add syntax. -/
def countTerm (e : Exponent) : Polynomial → Term
  | [] => .lit 0
  | a :: p => .plus (.lit (if a = e then 1 else 0)) (countTerm e p)

theorem countTerm_meaning (e : Exponent) (p : Polynomial) :
    evalTerm (countTerm e p) = multiplicity e p := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fun n => (if a = e then 1 else 0) + n) ih

def claimedCoefficient (e : Exponent) : Nat := multiplicity e (inflate table)

def coefficientFormula (e : Exponent) : Formula :=
  .equal (countTerm e expanded) (.lit (claimedCoefficient e))

def coefficientFormulas : List Exponent → Formula
  | [] => .equal (.lit 0) (.lit 0)
  | e :: es => .conj (coefficientFormula e) (coefficientFormulas es)

def coefficientCertificates : List Exponent → Proof
  | [] => .refl (.lit 0)
  | e :: es => .conj (.closed (countTerm e expanded) (.lit (claimedCoefficient e)))
      (coefficientCertificates es)

def formula : Formula := coefficientFormulas candidates
def certificate : Proof := coefficientCertificates candidates

theorem coefficientFormula_meaning (e : Exponent) :
    Holds (coefficientFormula e) ↔ multiplicity e expanded = claimedCoefficient e := by
  constructor
  · intro h
    exact (countTerm_meaning e expanded).symm.trans h
  · intro h
    exact (countTerm_meaning e expanded).trans h

theorem coefficientFormulas_meaning (es : List Exponent) :
    Holds (coefficientFormulas es) ↔
      ∀ e ∈ es, multiplicity e expanded = claimedCoefficient e := by
  induction es with
  | nil =>
    constructor
    · intro _ e he; cases he
    · intro _; rfl
  | cons a es ih =>
    constructor
    · intro h e he
      cases he with
      | head => exact (coefficientFormula_meaning a).1 h.1
      | tail _ he => exact ih.1 h.2 e he
    · intro h
      exact ⟨(coefficientFormula_meaning a).2 (h a (.head _)),
        ih.2 (fun e he => h e (.tail _ he))⟩

/-- A constructive elimination rule for finite Boolean conjunction. -/
theorem all_true_at {α : Type u} (f : α → Bool) (xs : List α)
    (h : xs.all f = true) (x : α) (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    have split_and (a b : Bool) (hab : (a && b) = true) : a = true ∧ b = true := by
      cases a <;> cases b <;> cases hab <;> exact ⟨rfl, rfl⟩
    have parts := split_and (f a) (xs.all f) h
    cases hx with
    | head => exact parts.1
    | tail _ hx => exact ih parts.2 hx

/-- Check the actual arithmetic leaves without using coefficient completeness. -/
theorem coefficientCalculations_checked : ∀ e ∈ candidates,
    checkClosed (countTerm e expanded) (.lit (claimedCoefficient e)) = true :=
  all_true_at _ candidates (by decide)

theorem coefficientCertificates_infer (es : List Exponent)
    (h : ∀ e ∈ es,
      checkClosed (countTerm e expanded) (.lit (claimedCoefficient e)) = true) :
    infer (coefficientCertificates es) = some (coefficientFormulas es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (.head _)
    have ht := ih (fun a ha => h a (.tail _ ha))
    exact infer_conj_of_infers (infer_closed_of_checked _ _ he) ht

theorem certificate_infers : infer certificate = some formula :=
  coefficientCertificates_infer candidates coefficientCalculations_checked

theorem certificate_accepted : check certificate formula = true :=
  check_of_infer certificate formula certificate_infers

/-- Derive the formula's truth from acceptance and proved checker soundness. -/
theorem certified_formula : Holds formula := check_sound certificate formula certificate_accepted

/-- An elementary membership test avoids the library's extensional proofs
inside its general list-membership decision procedure. -/
def member (e : Exponent) : Polynomial → Bool
  | [] => false
  | a :: p => if e = a then true else member e p

theorem member_sound (e : Exponent) (p : Polynomial) (h : member e p = true) : e ∈ p := by
  induction p with
  | nil => cases h
  | cons a p ih =>
    by_cases ha : e = a
    · exact ha ▸ List.Mem.head p
    · change (if e = a then true else member e p) = true at h
      rw [if_neg ha] at h
      exact .tail _ (ih h)

theorem member_complete (e : Exponent) (p : Polynomial) (h : e ∈ p) : member e p = true := by
  induction h with
  | head => exact if_pos rfl
  | tail a h ih =>
    change (if e = a then true else member e _) = true
    by_cases ha : e = a
    · exact if_pos ha
    · exact (if_neg ha).trans ih

theorem expanded_support : ∀ e ∈ expanded, e ∈ candidates := by
  intro e he
  exact member_sound e candidates (all_true_at (fun a => member a candidates) expanded
    (by decide) e he)

theorem table_support : ∀ e ∈ inflate table, e ∈ candidates := by
  intro e he
  exact member_sound e candidates (all_true_at (fun a => member a candidates) (inflate table)
    (by decide) e he)

theorem multiplicity_zero_of_not_mem (e : Exponent) (p : Polynomial)
    (h : e ∉ p) : multiplicity e p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a ≠ e := fun he => h (he ▸ List.Mem.head p)
    have hp : e ∉ p := fun he => h (.tail _ he)
    change (if a = e then 1 else 0) + multiplicity e p = 0
    rw [if_neg ha, ih hp]

theorem outside_candidates (e : Exponent) (h : e ∉ candidates) :
    multiplicity e expanded = 0 ∧ multiplicity e (inflate table) = 0 :=
  ⟨multiplicity_zero_of_not_mem e expanded (fun he => h (expanded_support e he)),
    multiplicity_zero_of_not_mem e (inflate table) (fun he => h (table_support e he))⟩

/-- The finite formula states equality of all polynomial coefficients. -/
theorem formula_meaning_all : Holds formula ↔
    ∀ e, multiplicity e expanded = multiplicity e (inflate table) := by
  constructor
  · intro h e
    cases hc : member e candidates with
    | true => exact (coefficientFormulas_meaning candidates).1 h e (member_sound e candidates hc)
    | false =>
      have he : e ∉ candidates := fun hm => Bool.noConfusion
        (hc.symm.trans (member_complete e candidates hm))
      have hz := outside_candidates e he
      exact hz.1.trans hz.2.symm
  · intro h
    exact (coefficientFormulas_meaning candidates).2 (fun e _ => h e)

/-- Every coefficient equality follows through the computed accepted
certificate and proved semantics, with no coefficient truth as an input. -/
theorem certified_coefficients :
    ∀ e, multiplicity e expanded = multiplicity e (inflate table) :=
  formula_meaning_all.1 certified_formula

/-- A corrupted mixed coefficient is rejected by this same arithmetic checker. -/
theorem wrong_mixed_coefficient_rejected :
    checkClosed (countTerm (1, 1) expanded) (.lit 5) = false := by decide

end Concise.CubicCheckerCore
