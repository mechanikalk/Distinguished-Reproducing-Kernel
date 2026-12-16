import ExactChecker

set_option autoImplicit false
set_option genInjectivity false

/- Concise/CompactCubicCore.lean, lines 20 to 50.
   Input SHA-256 0b91e81d1173dec887904dec0a22a3050961c9d52ff92f5912177b03f6941f4f -/

namespace Concise.CompactCubicCore

abbrev Exponent := Nat × Nat
abbrev Polynomial := List Exponent

/-- Distributive multiplication, retaining every summand. -/
def multiply (p q : Polynomial) : Polynomial :=
  p.flatMap fun a => q.map fun b => (a.1 + b.1, a.2 + b.2)

/-- The three summands of 1+x+y. -/
def linear : Polynomial := [(0, 0), (1, 0), (0, 1)]

/-- The full, uncollected cubic product. -/
def expanded : Polynomial := multiply (multiply linear linear) linear

/-- The proposed collected table, ordered by y-degree and then x-degree. -/
def table : List (Exponent × Nat) :=
  [((0, 0), 1), ((1, 0), 3), ((2, 0), 3), ((3, 0), 1),
   ((0, 1), 3), ((1, 1), 6), ((2, 1), 3),
   ((0, 2), 3), ((1, 2), 3), ((0, 3), 1)]

/-- Restore a collected table to the polynomial's multiplicity representation. -/
def inflate (t : List (Exponent × Nat)) : Polynomial :=
  t.flatMap fun term => List.replicate term.2 term.1

/-- All candidate exponents in the degree-three bounding square. -/
def candidates : List Exponent :=
  (List.range 4).flatMap fun y => (List.range 4).map fun x => (x, y)

/-- Structural multiplicity, independent of generic counting-library proofs. -/
def multiplicity (e : Exponent) : Polynomial → Nat
  | [] => 0
  | a :: p => (if a = e then 1 else 0) + multiplicity e p

#print axioms Exponent
#print axioms Polynomial
#print axioms multiply
#print axioms linear
#print axioms expanded
#print axioms table
#print axioms inflate
#print axioms candidates
#print axioms multiplicity

end Concise.CompactCubicCore

/- Concise/CubicCheckerCore.lean, lines 109 to 274.
   Input SHA-256 fe4e29786bc12358de18ea18df2c38d6574b1d2aad0f50e33fe3bea3c6d24756 -/

namespace Concise.CubicCheckerCore

open CompactCubicCore
universe u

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

#print axioms countTerm
#print axioms countTerm_meaning
#print axioms claimedCoefficient
#print axioms coefficientFormula
#print axioms coefficientFormulas
#print axioms coefficientCertificates
#print axioms formula
#print axioms certificate
#print axioms coefficientFormula_meaning
#print axioms coefficientFormulas_meaning
#print axioms all_true_at
#print axioms coefficientCalculations_checked
#print axioms coefficientCertificates_infer
#print axioms certificate_infers
#print axioms certificate_accepted
#print axioms certified_formula
#print axioms member
#print axioms member_sound
#print axioms member_complete
#print axioms expanded_support
#print axioms table_support
#print axioms multiplicity_zero_of_not_mem
#print axioms outside_candidates
#print axioms formula_meaning_all
#print axioms certified_coefficients
#print axioms wrong_mixed_coefficient_rejected

end Concise.CubicCheckerCore
