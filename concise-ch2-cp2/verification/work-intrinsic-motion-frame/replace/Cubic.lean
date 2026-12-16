import Concise.CubicCheckerBridge

/-!
Exact translations from the checked finite certificate into the inherited
arithmetic language. Every translation uses constructor congruence or
substitution. The accepted core certificate supplies the coefficient result.
-/

namespace Concise.CubicCheckerBridge

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open CompactCubicCore

theorem term_value_clean (ρ : Nat → Nat) (a : CubicCheckerCore.Term) :
    evalNumber ρ (term a) = CubicCheckerCore.evalTerm a := by
  induction a with
  | lit n => rfl
  | plus a b ha hb => exact congrArg₂ Nat.add ha hb

theorem term_closedValue_clean (a : CubicCheckerCore.Term) :
    closedValue (term a) = some (CubicCheckerCore.evalTerm a) := by
  induction a with
  | lit n => rfl
  | plus a b ha hb =>
    change (closedValue (term a) >>= fun i =>
      closedValue (term b) >>= fun j => some (i + j)) = _
    rw [ha,hb]
    rfl

theorem sentence_meaning_clean (ρ : Nat → Nat) (φ : CubicCheckerCore.Formula) :
    numberFormula ρ (sentence φ) ↔ CubicCheckerCore.Holds φ := by
  induction φ with
  | equal a b =>
    have h := term_value_clean ρ a
    have k := term_value_clean ρ b
    exact ⟨fun g => h.symm.trans (g.trans k), fun g => h.trans (g.trans k.symm)⟩
  | conj a b ha hb =>
    exact ⟨fun g => ⟨ha.mp g.1,hb.mp g.2⟩,fun g => ⟨ha.mpr g.1,hb.mpr g.2⟩⟩

theorem countTerm_translation_clean (e : Exponent) (p : Polynomial) :
    term (CubicCheckerCore.countTerm e p) = CubicCertificate.countTerm e p := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (ATerm.plus (.lit (if a = e then 1 else 0))) ih

theorem coefficientFormulas_translation_clean (es : List Exponent) :
    sentence (CubicCheckerCore.coefficientFormulas es) = CubicCertificate.coefficientFormulas es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact congrArg₂ (fun a b => NFormula.conj
      (.equal a (.lit (CubicCertificate.claimedCoefficient e))) b)
      (countTerm_translation_clean e expanded) ih

theorem coefficientCertificates_translation_clean (es : List Exponent) :
    proof (CubicCheckerCore.coefficientCertificates es) = CubicCertificate.coefficientCertificates es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact congrArg₂ (fun a b => TraceProof.conj
      (.base (.eq (.closed (a,.lit (CubicCertificate.claimedCoefficient e))))) b)
      (countTerm_translation_clean e expanded) ih

theorem formula_translation_clean : sentence CubicCheckerCore.formula = CubicCertificate.formula :=
  coefficientFormulas_translation_clean candidates

theorem certificate_translation_clean : proof CubicCheckerCore.certificate = CubicCertificate.certificate :=
  coefficientCertificates_translation_clean candidates

#print axioms term_value_clean
#print axioms term_closedValue_clean
#print axioms sentence_meaning_clean
#print axioms countTerm_translation_clean
#print axioms coefficientFormulas_translation_clean
#print axioms coefficientCertificates_translation_clean
#print axioms formula_translation_clean
#print axioms certificate_translation_clean

end Concise.CubicCheckerBridge

namespace Concise.CubicCertificate

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open CompactCubicCore CubicCheckerBridge

theorem countTerm_meaning_clean (ρ : ℕ → ℕ) (e : Exponent) (p : Polynomial) :
    evalNumber ρ (countTerm e p) = multiplicity e p :=
  (congrArg (evalNumber ρ) (countTerm_translation_clean e p)).symm.trans
    ((term_value_clean ρ _).trans (CubicCheckerCore.countTerm_meaning e p))

theorem countTerm_closedValue_clean (e : Exponent) (p : Polynomial) :
    closedValue (countTerm e p) = some (multiplicity e p) :=
  (congrArg closedValue (countTerm_translation_clean e p)).symm.trans
    ((term_closedValue_clean _).trans (congrArg some (CubicCheckerCore.countTerm_meaning e p)))

theorem coefficientFormulas_meaning_clean (ρ : ℕ → ℕ) (es : List Exponent) :
    numberFormula ρ (coefficientFormulas es) ↔
      ∀ e ∈ es, multiplicity e expanded = claimedCoefficient e := by
  rw [← coefficientFormulas_translation_clean es]
  exact (sentence_meaning_clean ρ _).trans (CubicCheckerCore.coefficientFormulas_meaning es)

theorem formula_meaning_clean (ρ : ℕ → ℕ) :
    numberFormula ρ formula ↔
      ∀ e ∈ candidates, multiplicity e expanded = multiplicity e (inflate table) :=
  coefficientFormulas_meaning_clean ρ candidates

theorem expanded_support_clean : ∀ e ∈ expanded, e ∈ candidates :=
  CubicCheckerCore.expanded_support

theorem table_support_clean : ∀ e ∈ inflate table, e ∈ candidates :=
  CubicCheckerCore.table_support

theorem outside_candidates_clean (e : Exponent) (h : e ∉ candidates) :
    multiplicity e expanded = 0 ∧ multiplicity e (inflate table) = 0 :=
  CubicCheckerCore.outside_candidates e h

theorem formula_meaning_all_clean (ρ : ℕ → ℕ) :
    numberFormula ρ formula ↔
      ∀ e, multiplicity e expanded = multiplicity e (inflate table) := by
  rw [← formula_translation_clean]
  exact (sentence_meaning_clean ρ _).trans CubicCheckerCore.formula_meaning_all

theorem certified_coefficients_clean :
    ∀ e, multiplicity e expanded = multiplicity e (inflate table) := by
  apply (formula_meaning_all_clean (fun _ => 0)).mp
  rw [← formula_translation_clean]
  exact (sentence_meaning_clean _ _).mpr CubicCheckerCore.certified_formula

#print axioms countTerm_meaning_clean
#print axioms countTerm_closedValue_clean
#print axioms coefficientFormulas_meaning_clean
#print axioms formula_meaning_clean
#print axioms expanded_support_clean
#print axioms table_support_clean
#print axioms outside_candidates_clean
#print axioms formula_meaning_all_clean
#print axioms certified_coefficients_clean

end Concise.CubicCertificate

namespace Concise.CubicSolution

open CompactCubicCore

theorem cubClean_pair_beq (a e : Exponent) : (a == e) = true ↔ a = e := by
  have split (x y : Bool) (h : (x && y) = true) : x = true ∧ y = true := by
    cases x <;> cases y <;> cases h
    exact ⟨rfl,rfl⟩
  obtain ⟨a,b⟩ := a
  obtain ⟨c,d⟩ := e
  constructor
  · intro h
    have w := split (decide (a = c)) (decide (b = d)) h
    exact congrArg₂ Prod.mk (of_decide_eq_true w.1) (of_decide_eq_true w.2)
  · intro h
    change (decide (a = c) && decide (b = d)) = true
    have ac : a = c := congrArg Prod.fst h
    have bd : b = d := congrArg Prod.snd h
    exact congrArg₂ Bool.and (decide_eq_true ac) (decide_eq_true bd)

/-- Compare the tail-recursive count with the structural sum at any accumulator. -/
theorem cubClean_count_acc (e : Exponent) (p : Polynomial) (n : Nat) :
    List.countP.go (fun a => a == e) p n = n + multiplicity e p := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih =>
    change (bif (a == e) then List.countP.go (fun x => x == e) p (n + 1)
      else List.countP.go (fun x => x == e) p n) =
        n + ((if a = e then 1 else 0) + multiplicity e p)
    cases h : a == e with
    | true =>
      have eq : a = e := (cubClean_pair_beq a e).mp h
      rw [if_pos eq]
      exact (ih (n + 1)).trans (Nat.add_assoc n 1 _)
    | false =>
      have ne : a ≠ e := fun eq => Bool.noConfusion (h.symm.trans ((cubClean_pair_beq a e).mpr eq))
      rw [if_neg ne, Nat.zero_add]
      exact ih n

theorem multiplicity_eq_count_clean (e : Exponent) (p : Polynomial) :
    multiplicity e p = p.count e :=
  (Nat.zero_add _).symm.trans (cubClean_count_acc e p 0).symm

#print axioms cubClean_pair_beq
#print axioms cubClean_count_acc
#print axioms multiplicity_eq_count_clean

end Concise.CubicSolution
