import Concise.CompactCubicCore
import Concise.MemberGeometry

/-!
# An explicit internal certificate for the finite cubic coefficient computation

Each arithmetic left-hand side retains all 27 contributions of the distributed
product, as additions of zero-or-one indicators. The right-hand side is the
coefficient claimed by the separately supplied collected table. Sixteen such
equations cover the whole bounding square. The support lemmas below explain
why these are precisely the full polynomial coefficient-equality claim.

The certificate is constructed from closed-calculation and conjunction rules
of the unchanged TraceProof checker. Acceptance is calculated, without a truth
argument or a call to semantic completeness. The resulting certificate is an
actual proof member of either signed geometric solution, with the original
source, formula, certificate, and entire valuation preserved in its history.
This certifies finite coefficient arithmetic; the complex geometric bridge
remains a separate Lean theorem.
-/

namespace Concise.CubicCertificate

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open CompactCubicCore SolutionMembership

/-- Compile every individual distributed contribution into addition syntax.
The exponent comparisons are resolved when this finite syntax is generated;
the count itself is computed by the existing arithmetic proof checker. -/
def countTerm (e : Exponent) : Polynomial → ATerm
  | [] => .lit 0
  | a :: p => .plus (.lit (if a = e then 1 else 0)) (countTerm e p)

/-- The compiler agrees with the original structural multiplicity for every
polynomial, not just for this particular coefficient table. -/
theorem countTerm_meaning (ρ : ℕ → ℕ) (e : Exponent) (p : Polynomial) :
    evalNumber ρ (countTerm e p) = multiplicity e p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [countTerm, evalNumber, CompactCubicCore.multiplicity, ih]

theorem countTerm_closedValue (e : Exponent) (p : Polynomial) :
    closedValue (countTerm e p) = some (multiplicity e p) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [countTerm, closedValue, ih, CompactCubicCore.multiplicity]

theorem countTerm_closed (e : Exponent) (p : Polynomial) :
    termRegisters (countTerm e p) = ∅ := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [countTerm, termRegisters, ih, Finset.union_empty]

/-- The proposed right-hand side is read only from the collected table. -/
def claimedCoefficient (e : Exponent) : ℕ := multiplicity e (inflate table)

/-- An actual sum of 27 individual indicators equals the claimed coefficient. -/
def coefficientEquation (e : Exponent) : Equation :=
  (countTerm e expanded, .lit (claimedCoefficient e))

/-- Conjoin the finite coefficient equations, with an empty-conjunction unit. -/
def coefficientFormulas : List Exponent → NFormula
  | [] => .equal (.lit 0) (.lit 0)
  | e :: es => .conj (.equal (coefficientEquation e).1 (coefficientEquation e).2)
      (coefficientFormulas es)

/-- All sixteen coefficients, including the six zero coefficients. -/
def formula : NFormula := coefficientFormulas candidates

/-- Generate proof syntax directly, without accepting a semantic truth proof. -/
def coefficientCertificates : List Exponent → TraceProof
  | [] => .base (.eq (.refl (.lit 0)))
  | e :: es => .conj (.base (.eq (.closed (coefficientEquation e))))
      (coefficientCertificates es)

/-- An explicit finite certificate for the actual cubic computation. -/
def certificate : TraceProof := coefficientCertificates candidates

/-- The structural encoder produces exactly the inherited canonical code. -/
def certificateCode : ℕ := ConstructiveEncoders.encodeTraceProof certificate

theorem certificateCode_eq_legacy : certificateCode = encodeTraceProof certificate :=
  ConstructiveEncoders.encodeTraceProof_eq certificate

theorem coefficientFormulas_meaning (ρ : ℕ → ℕ) (es : List Exponent) :
    numberFormula ρ (coefficientFormulas es) ↔
      ∀ e ∈ es, multiplicity e expanded = claimedCoefficient e := by
  induction es with
  | nil => simp [coefficientFormulas, numberFormula, evalNumber]
  | cons e es ih =>
    simp only [coefficientFormulas, numberFormula, coefficientEquation,
      countTerm_meaning, evalNumber, ih, List.mem_cons, forall_eq_or_imp]

/-- Exact semantics of the internal formula, derived from its compiled syntax. -/
theorem formula_meaning (ρ : ℕ → ℕ) :
    numberFormula ρ formula ↔
      ∀ e ∈ candidates, multiplicity e expanded = multiplicity e (inflate table) :=
  coefficientFormulas_meaning ρ candidates

/-- The independently computed product has no exponent outside the square. -/
theorem expanded_support : ∀ e ∈ expanded, e ∈ candidates := by
  have h : expanded.all (fun e => decide (e ∈ candidates)) = true := by decide
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

/-- The proposed table also has no exponent outside that same square. -/
theorem table_support : ∀ e ∈ inflate table, e ∈ candidates := by
  have h : (inflate table).all (fun e => decide (e ∈ candidates)) = true := by decide
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem multiplicity_zero_of_not_mem (e : Exponent) (p : Polynomial)
    (h : e ∉ p) : multiplicity e p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha : a ≠ e := fun he => h (by simp [he])
    have hp : e ∉ p := fun he => h (List.mem_cons_of_mem a he)
    simp only [CompactCubicCore.multiplicity, if_neg ha, ih hp, Nat.zero_add]

/-- Outside the finite square both polynomials have coefficient zero. -/
theorem outside_candidates (e : Exponent) (h : e ∉ candidates) :
    multiplicity e expanded = 0 ∧ multiplicity e (inflate table) = 0 :=
  ⟨multiplicity_zero_of_not_mem e expanded (fun he => h (expanded_support e he)),
    multiplicity_zero_of_not_mem e (inflate table) (fun he => h (table_support e he))⟩

/-- The sixteen-row formula is equivalent to equality of every coefficient,
not just equality at a chosen sample of monomials. -/
theorem formula_meaning_all (ρ : ℕ → ℕ) :
    numberFormula ρ formula ↔
      ∀ e, multiplicity e expanded = multiplicity e (inflate table) := by
  rw [formula_meaning]
  constructor
  · intro h e
    by_cases he : e ∈ candidates
    · exact h e he
    · obtain ⟨hp, ht⟩ := outside_candidates e he
      exact hp.trans ht.symm
  · intro h e _
    exact h e

/-- Check all sixteen arithmetic leaves by kernel reduction. Neither the
coefficient-completeness theorem nor semantic truth is an input. -/
theorem coefficientCalculations_checked :
    ∀ e ∈ candidates, checkClosed (coefficientEquation e) = true := by
  have h : candidates.all (fun e => checkClosed (coefficientEquation e)) = true := by decide
  simpa only [List.all_eq_true] using h

/-- Structural assembly preserves the checker's exact inferred conclusion. -/
theorem coefficientCertificates_infer (es : List Exponent)
    (h : ∀ e ∈ es, checkClosed (coefficientEquation e) = true) :
    inferTraceProof (coefficientCertificates es) = some (coefficientFormulas es) := by
  induction es with
  | nil => simp [coefficientCertificates, coefficientFormulas, inferTraceProof,
      inferNProof, inferAProof]
  | cons e es ih =>
    have he := h e (by simp)
    have ht : ∀ a ∈ es, checkClosed (coefficientEquation a) = true :=
      fun a ha => h a (List.mem_cons_of_mem e ha)
    simp [coefficientCertificates, coefficientFormulas, inferTraceProof,
      inferNProof, inferAProof, he, ih ht]

/-- Acceptance of the complete explicit finite inference tree. -/
theorem certificate_infers : inferTraceProof certificate = some formula :=
  coefficientCertificates_infer candidates coefficientCalculations_checked

theorem certificate_accepted : checkTraceProof certificate formula = true :=
  (checkTraceProof_iff certificate formula).2 certificate_infers

/-- Acceptance uses the original decoder and checker on their actual codes. -/
theorem certificateCode_accepted :
    checkTraceProofCode certificateCode (encodeNFormula formula) = true :=
  (ConstructiveWitness.legacy_accepts_encoded certificate formula).2 certificate_infers

/-- Changing the mixed coefficient from six to five is rejected by the same
arithmetic leaf checker used by the accepted certificate. -/
theorem wrong_mixed_coefficient_rejected :
    checkClosed (countTerm (1, 1) expanded, .lit 5) = false := by decide

theorem formula_closed : formulaRegisters formula = ∅ := by
  decide

theorem formula_supported : traceSupported formula = true := by
  decide

/-- The polynomial coefficient claim follows from checking the explicit
certificate, rather than supplying that claim to a completeness theorem. -/
theorem certified_coefficients :
    ∀ e, multiplicity e expanded = multiplicity e (inflate table) :=
  (formula_meaning_all (fun _ => 0)).1
    (ConstructiveCertifiedSoundness.legacy_checked_sound certificateCode formula certificateCode_accepted _)

/-- For either sign, the existing construction supplies the admitted source.
The caller provides neither a truth premise nor an admission premise. -/
theorem solution_member (compact : Bool) (ρ : ℕ → ℕ) :
    ∃ s : (datum compact).State, ProofMember s ρ certificateCode formula := by
  obtain ⟨s, hs⟩ := (datum compact).nonempty
  exact ⟨s, (proofMember_iff s ρ certificateCode formula).2
    ⟨hs, certificateCode_accepted⟩⟩

/-- Every original section, the exact formula and certificate, and every
valuation entry persist throughout an actual geometric solution history. -/
theorem solution_member_history (compact : Bool) (ρ : ℕ → ℕ) :
    ∃ s : (datum compact).State,
      ProofMember s ρ certificateCode formula ∧
      Geometry.History (traceCertificatePacket s ρ certificateCode formula)
        ((fun n => (executionDatum compact).orbit n
          (traceCertificatePacket s ρ certificateCode formula)),
          fun _ => (Geometry.solution (ℕ ⊕ ℕ)).val.1 compact) ∧
      ∀ n,
        sourceView ((executionDatum compact).orbit n
          (traceCertificatePacket s ρ certificateCode formula)) = (datum compact).orbit n s ∧
        ((executionDatum compact).orbit n
          (traceCertificatePacket s ρ certificateCode formula)).content (.inr 0) =
          naturalSection compact (encodeNFormula formula) ∧
        ((executionDatum compact).orbit n
          (traceCertificatePacket s ρ certificateCode formula)).content (.inr 1) =
          naturalSection compact certificateCode ∧
        ∀ j, ((executionDatum compact).orbit n
          (traceCertificatePacket s ρ certificateCode formula)).content (.inr (j + 2)) =
          naturalSection compact (ρ j) := by
  obtain ⟨s, hs⟩ := solution_member compact ρ
  refine ⟨s, hs, MemberGeometry.packet_history hs, ?_⟩
  intro n
  have h := proofMember_history hs n
  exact ⟨h.1, h.2.2.2⟩

end Concise.CubicCertificate
